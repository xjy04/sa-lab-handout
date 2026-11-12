package pku;

import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Return;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

public class CombinedPointerAnalysis {

    private record IField(int h, JField f) {}
    private record AElem0(int h) {}
    private record AElemPos(int h) {}
    private final CourseResult result;
    private record Query(int id,JMethod m,Var x) {}
    public final Map<Object, Set<Integer>> pointers = new HashMap<>();
    public final Map<Stmt, Integer> newIds = new HashMap<>();
    private final List<Query> queries = new ArrayList<>();
    private Map<CombinedSignAnalysis.RKey, Set<Stmt>> reachableIn = Map.of();
    private Map<CombinedSignAnalysis.Key, Sign> indexsignIn = Map.of();
    private final Set<JMethod> appMethods = new HashSet<>();
    public record LRet (Ctx c,JMethod m) {}
    private record InnerKey(int h, int bucket) {}
    private final Map<InnerKey, Integer> innerIds = new HashMap<>();
    private int innerNext = -1_000_000;
    public CombinedPointerAnalysis(CourseResult result) {
        this.result = result;
    }

    private Set<Integer> of(Object key) {
        return pointers.computeIfAbsent(key, k -> new TreeSet<>());
    }

    private static int idOf(Invoke call) {
        return ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
    }
    private final Map<JMethod, Set<Ctx>> active = new HashMap<>(); 
    private int innerId(int h, int bucket) {
        return innerIds.computeIfAbsent(new InnerKey(h, bucket), k -> innerNext--);
    }
    public void solve(Map<CombinedSignAnalysis.RKey, Set<Stmt>> reachable, Map<CombinedSignAnalysis.Key, Sign> indexsign) {
        this.reachableIn = reachable;
        this.indexsignIn = indexsign;
        pointers.clear(); 
        active.clear(); 
        newIds.clear(); 
        queries.clear();
        appMethods.clear();
        innerIds.clear();
        innerNext = -1_000_000;
        Ctx mainCtx = new Ctx(List.of());
		JMethod mainMethod = World.get().getMainMethod();
        active.computeIfAbsent(mainMethod, k -> new HashSet<>()).add(mainCtx);
        IR ir = mainMethod.getIR();
		for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
    		if (cls.getName().equals("benchmark.internal.Benchmark")) continue;
    		for (JMethod m : cls.getDeclaredMethods()) {
        		if (m.isAbstract() || m.isNative()) continue;
                appMethods.add(m);
        		List<Stmt> stmts = m.getIR().getStmts();
        		for (int i = 0; i < stmts.size(); i++) {
            		Stmt s = stmts.get(i);
            		if (s instanceof Invoke call) {
                		var ref = call.getInvokeExp().getMethodRef();
                		if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) {
                    		switch (ref.getName()) {
                        		case "alloc" -> {
                        	    	int j = i + 1;
                        	    	while (j < stmts.size() && !(stmts.get(j) instanceof New)) j++;
                        	    	if (j < stmts.size()) newIds.put(stmts.get(j), idOf(call));
                        		}
                        		case "test" -> queries.add(new Query(idOf(call), m, (Var)call.getInvokeExp().getArg(1)));
                    		}
                		}
            		}
        		}
			}
		}
        int internal = -1;
        for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
            if (cls.getName().equals("benchmark.internal.Benchmark")) continue;
            for (JMethod m : cls.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) continue;
                for (Stmt s : m.getIR().getStmts())
                    if (s instanceof New && !newIds.containsKey(s))
                        newIds.put(s, internal--);
            }
        }
        boolean changed = true;
        while (changed) {
            changed = false;
			for (var e : new ArrayList<>(active.entrySet())) {
                for (Ctx c : new ArrayList<>(e.getValue())) {
					for (Stmt s : e.getKey().getIR().getStmts()) {
						changed |= apply(c, s, e.getKey());
					}
				}
			}
            //for (Stmt s : stmts) changed |= apply(s);
        }
		for (Query q : queries) {
            Set<Integer> acc = new TreeSet<>();
            for (Ctx c : active.getOrDefault(q.m(),Set.of())) acc.addAll(pointers.getOrDefault(new LVar(c,q.x()), Set.of()));
            result.pointsTo(q.id(), acc);
        }
    }

    private boolean apply(Ctx c, Stmt s,JMethod m) {
        if (!reachableIn.getOrDefault(new CombinedSignAnalysis.RKey(m, c), Set.of()).contains(s))
            return false;
        boolean changed = false;
        if (s instanceof New n && newIds.containsKey(s)) {
            changed |= of(new LVar(c,n.getLValue())).add(newIds.get(s));
        }
        else if (s instanceof Copy copy) {
            changed |= of(new LVar(c,copy.getLValue())).addAll(of(new LVar(c,copy.getRValue())));
        }
        else if (s instanceof StoreField sf) {
            Var y = (Var)sf.getRValue();
            if (sf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                JField f = ifa.getFieldRef().resolve();
                for (int h : new ArrayList<>(of(new LVar(c,ifa.getBase()))))
                    changed |= of(new IField(h, f)).addAll(of(new LVar(c,y)));
            } else if (sf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                changed |= of(sfa.getFieldRef().resolve()).addAll(of(new LVar(c,y)));
            }
        }
        else if (s instanceof LoadField lf) {
            Var x = (Var)lf.getLValue();
            if (lf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                Var y = ifa.getBase();
                JField f = ifa.getFieldRef().resolve();
                for (int h : new ArrayList<>(of(new LVar(c,y))))
                    changed |= of(new LVar(c,x)).addAll(of(new IField(h, f)));
            }
            else if (lf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                changed |= of(new LVar(c,x)).addAll(of(sfa.getFieldRef().resolve()));
            }

        } else if (s instanceof StoreArray sa) {
            Var a = sa.getArrayAccess().getBase();
            Var y = (Var) sa.getRValue();
            for (int h : new ArrayList<>(of(new LVar(c,a)))) {
                Sign idx = indexsignIn.getOrDefault(new CombinedSignAnalysis.Key(c, s), Sign.TOP);
                switch (idx) {
                    case ZERO -> { changed |= of(new AElem0(h)).addAll(of(new LVar(c,y))); }
                    case POS  -> { changed |= of(new AElemPos(h)).addAll(of(new LVar(c,y))); }
                    default   -> { 
                        changed |= of(new AElem0(h)).addAll(of(new LVar(c,y)));
                        changed |= of(new AElemPos(h)).addAll(of(new LVar(c,y)));
                    }
                }
            }
        } else if (s instanceof LoadArray la) {
            Var a = la.getArrayAccess().getBase();
            Var x = (Var) la.getLValue();
            boolean inner = x.getType() instanceof pascal.taie.language.type.ArrayType;
            for (int h : new ArrayList<>(of(new LVar(c,a)))) {
                Sign idx = indexsignIn.getOrDefault(new CombinedSignAnalysis.Key(c, s), Sign.TOP);
                switch (idx) {
                    case ZERO -> { 
                        changed |= of(new LVar(c,x)).addAll(of(new AElem0(h))); 
                        if (inner) changed |= of(new LVar(c, x)).add(innerId(h, 0));
                    }
                    case POS  -> { 
                        changed |= of(new LVar(c,x)).addAll(of(new AElemPos(h))); 
                        if (inner) changed |= of(new LVar(c, x)).add(innerId(h, 1));
                    }
                    default   -> { 
                        changed |= of(new LVar(c,x)).addAll(of(new AElem0(h)));
                        changed |= of(new LVar(c,x)).addAll(of(new AElemPos(h)));
                        if (inner) changed |= of(new LVar(c, x)).add(innerId(h, 0));
                        if (inner) changed |= of(new LVar(c, x)).add(innerId(h, 1));
                    }
                }
            }
        } else if (s instanceof Return ret) {
            if (ret.getValue() != null)
            changed |= of(new LRet(c,m)).addAll(of(new LVar(c,ret.getValue())));
        } else if (s instanceof Invoke call) {
            changed |= applyInvoke(call, m, c);
        }
        return changed;
    }
	private boolean applyInvoke(Invoke call, JMethod m, Ctx c) {
	    boolean changed = false;
        var ref = call.getInvokeExp().getMethodRef();
        if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) return false;
        Set<JMethod> targets = new HashSet<>();
        Var This = null;
    	if (call.getInvokeExp() instanceof InvokeInstanceExp iie) {
     	    This = iie.getBase();
    	    if(call.isSpecial()) targets.add(ref.resolve());
			else targets = Cha.targets(iie);
    	} else {
    	    if(ref.resolve() != null) targets.add(ref.resolve());
		}
        targets.removeIf(t -> !appMethods.contains(t) || t.getIR() == null);
    	for (JMethod t : targets) {
        	IR ir = t.getIR();
        	Ctx c1 = c.insert(call);
        	if (active.computeIfAbsent(t, k -> new HashSet<>()).add(c1)) changed = true;
            if (This != null && ir.getThis() != null) changed |= of(new LVar(c1,ir.getThis())).addAll(of(new LVar(c,This)));
            var args = call.getInvokeExp().getArgs();
            var params = ir.getParams();
            for (int i = 0; i < args.size(); i++) changed |= of(new LVar(c1,params.get(i))).addAll(of(new LVar(c,args.get(i))));
            Var r = call.getResult();
            if (r != null) changed |= of(new LVar(c,r)).addAll(of(new LRet(c1,t)));
        }
    	return changed;
	}
}