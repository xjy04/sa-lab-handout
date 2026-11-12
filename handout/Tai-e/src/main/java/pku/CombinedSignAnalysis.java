package pku;

import pascal.taie.World;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.BinaryExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.language.classes.JMethod;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.LoadArray;
import java.util.Set;
import java.util.HashSet;
import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;
import java.util.ArrayList;
import java.util.List;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.language.type.ArrayType;
public class CombinedSignAnalysis {
	private static final boolean[][] T_LT = {
    	{true,  true,  true },
    	{false, false, true },
 	   	{false, false, true },
	};
	private static final boolean[][] T_LE = {
    	{true,  true,  true },
    	{false, true,  true },
   		{false, false, true },
	};
	private static final boolean[][] T_EQ = {
        {true,  false, false},
    	{false, true,  false},
  		{false, false, true },
	};
    private static final boolean[][] T_NE = {
        {true,  true, true},
        {true, false,  true},
        {true, true, true },
    };
    private static boolean[][] transpose(boolean[][] t) {
    	boolean[][] r = new boolean[3][3];
    	for (int i = 0; i < 3; i++)
        	for (int j = 0; j < 3; j++)
            	r[i][j] = t[j][i];
    	return r;
	}
    private static boolean[][] tableOf(ConditionExp.Op op, boolean negate) {
    	if (negate) op = switch (op) {
        	case LT -> ConditionExp.Op.GE;
        	case LE -> ConditionExp.Op.GT;
    	    case EQ -> ConditionExp.Op.NE;
	        case GT -> ConditionExp.Op.LE;
        	case GE -> ConditionExp.Op.LT;
        	case NE -> ConditionExp.Op.EQ;
    	};
        return switch (op) {
        	case LT -> T_LT;
	        case LE -> T_LE;
    	    case EQ -> T_EQ;
        	case NE -> T_NE;
        	case GT -> transpose(T_LT);
        	case GE -> transpose(T_LE);
    	};
	}
	public record Key (Ctx ctx, Stmt stmt) {}
    private final Map<Key, Map<Var, Sign>> inFacts = new HashMap<>();
    private final Map<Key, Map<Var, Sign>> outFacts = new HashMap<>();
    private final CourseResult result = new CourseResult();
    private final List<Invoke> queries = new ArrayList<>();
    private final Map<Stmt, CFG<Stmt>> cfgCache = new HashMap<>();
	private final Map<JMethod, CFG<Stmt>> cfgByMethod = new HashMap<>();
	private final Map<Ctx,Key> From=new HashMap<>();
	private final Map<Key,Sign> Ret=new HashMap<>();
	private final Map<Key,Map<Var, Sign>> funIn=new HashMap<>();
	private final Map<If, Stmt> trueSucc=new HashMap<>();
    private final Map<Ctx, Set<JMethod>> allctx = new HashMap<>();
    private record IField(int h, JField f) {}
    private final Map<IField, Sign> fieldSigns = new HashMap<>();
    private final Map<JField, Sign> staticSigns = new HashMap<>();
    private final Map<JField, List<Stmt>> intFieldLoads = new HashMap<>();
    private Map<Object, Set<Integer>> ptsSnapshot = Map.of();
    private Map<Stmt, Integer> allocIds = Map.of();
    private record SAElem0(int h) {}
    private record SAElemPos(int h) {} 
    private final Map<Object, Sign> arrSigns = new HashMap<>();
    private final List<Stmt> intArrLoads = new ArrayList<>();  
	private final Set<JField> ctorWritten = new HashSet<>();
	private String show(Ctx c) {
    	return "[" + c.sites().stream()
    	        .map(x -> x.getMethodRef().getName() + "@" + x.getLineNumber())
    	        .reduce((a, b) -> a + "," + b).orElse("") + "]";
	}
	private void buildAllCFGs() {
    	World.get().getClassHierarchy().applicationClasses().forEach(c -> {
        	if (c.getName().equals("benchmark.internal.Benchmark")) return;
	        for (JMethod m : c.getDeclaredMethods()) {
    	        if (m.isAbstract() || m.isNative()) continue;
        	    IR ir = m.getIR();
            	CFG<Stmt> cfg = new CFGBuilder(AnalysisConfig.of("cfg", "exception", null, "dump", false)).analyze(ir);
   	            cfgByMethod.put(m, cfg);
				if (m.getName().equals("<init>")) {
                    for (Stmt s : cfg) {
                        if (s instanceof StoreField sf
                            && sf.getFieldAccess() instanceof InstanceFieldAccess ifa
                            && isInt(ifa.getFieldRef().resolve().getType())) {
                            ctorWritten.add(ifa.getFieldRef().resolve());
        				}
    				}
				}
    	        for (Stmt s : cfg) {
					cfgCache.put(s, cfg);
					if (s instanceof Invoke call 
						&& call.getInvokeExp().getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                        && call.getInvokeExp().getMethodRef().getName().equals("testSign")) 
                        queries.add(call);
					if (s instanceof If ifs) {
                        trueSucc.put(ifs, ifs.getTarget());
                    }
                    if (s instanceof LoadField lf
                        && isInt(lf.getFieldRef().resolve().getType())) {
                        JField f = lf.getFieldRef().resolve();
                        intFieldLoads.computeIfAbsent(f, k -> new ArrayList<>()).add(s);
                    }
                    if (s instanceof LoadArray la && isInt(((Var) la.getLValue()).getType())) {
                        intArrLoads.add(s);
                    }
				}
        	}
  	  });
	}
	private Map<Var, Sign> getInFacts(Key k) {
        return inFacts.computeIfAbsent(k, x -> new HashMap<>());
    }
    private Map<Var, Sign> getOutFacts(Key k) {
        return outFacts.computeIfAbsent(k, x -> new HashMap<>());
    }
	private Map<Var, Sign> getFunIn(Key k) {
        return funIn.computeIfAbsent(k, x -> new HashMap<>());
    }

	private java.util.Optional<Map<Var, Sign>> compress(
 	       If ifs, boolean trueBranch, Map<Var, Sign> env) {
	    ConditionExp cond = ifs.getCondition();
    	Var x =cond.getOperand1();
		Var y = cond.getOperand2();
 	    Sign xs = env.getOrDefault(x, Sign.UNINIT);
    	Sign ys = env.getOrDefault(y, Sign.UNINIT);

   		boolean[][] tab = tableOf(cond.getOperator(), !trueBranch); 
    	Sign[] xa=xs.expand();
    	Sign[] ya=ys.expand();
    	boolean[] xok = new boolean[3], yok = new boolean[3];
   		for (Sign a : xa) 
			for (Sign b : ya)    
			    if (tab[a.idx()][b.idx()]) { xok[a.idx()] = true; yok[b.idx()] = true; }

  		var xNew =(xs == Sign.UNINIT)?java.util.Optional.of(Sign.UNINIT): Sign.of(xok[0], xok[1], xok[2]);
        var yNew =(ys == Sign.UNINIT)?java.util.Optional.of(Sign.UNINIT): Sign.of(yok[0], yok[1], yok[2]);

    	if (xNew.isEmpty() || yNew.isEmpty()) return java.util.Optional.empty();
    	Map<Var, Sign> r = new HashMap<>(env);
    	r.put(x, xNew.get());
    	if (y != null) r.put(y, yNew.get());
   		return java.util.Optional.of(r);
	}
    public record RKey(JMethod m,Ctx c) {}
    public record SignPhaseResult(Map<RKey, Set<Stmt>> reachable, Map<Key, Sign> indexsign) {}
    private Deque<Key> worklist = new ArrayDeque<>();
    private Set<Integer> ptsOf(Ctx c, Var v) {
        return ptsSnapshot.getOrDefault(new LVar(c, v), Set.of());
    }
    private static boolean isInt(Type t) {
        return t instanceof pascal.taie.language.type.IntType;
    }
    private void bindCall(JMethod callee, Invoke call, Ctx c, Var recv, Key callerKey, Map<Var, Sign> in, Map<Var, Sign> out) {
		
        if (!cfgByMethod.containsKey(callee)) return;
		IR calleeIR = callee.getIR();
        Ctx c1 = c.insert(call);
        Key k1 = new Key(c1, cfgByMethod.get(callee).getEntry());
        From.put(c1, callerKey);
		boolean fresh = allctx.computeIfAbsent(c1, x -> new HashSet<>()).add(callee);
		if (fresh) {
		    worklist.offer(k1);
	    	CFG<Stmt> cfg = cfgByMethod.get(callee);
    		for (Stmt succ : cfg.getSuccsOf(cfg.getEntry()))
        		worklist.offer(new Key(c1, succ));
		}
        if (recv != null && calleeIR.getThis() != null) {
            Map<Var, Sign> funIn1 = getFunIn(k1);
            Sign old = funIn1.getOrDefault(calleeIR.getThis(), Sign.UNINIT);
            Sign delta = in.getOrDefault(recv, Sign.UNINIT);
            Sign New = old.join(delta);
            if (!New.equals(old)) { 
                funIn1.put(calleeIR.getThis(), New); 
                worklist.offer(k1); 
            }
        }
        var args = call.getInvokeExp().getArgs();
        var params = calleeIR.getParams();
        Map<Var, Sign> FunIn = getFunIn(k1);
        boolean updated = false;
        for (int i = 0; i < args.size(); i++) {
            Sign old = FunIn.getOrDefault(params.get(i), Sign.UNINIT);
			Sign delta=in.getOrDefault(args.get(i), Sign.UNINIT);
			Sign New = old.join(delta);
            if(!New.equals(old)) {
				FunIn.put(params.get(i),New);
				updated=true;
			}
        }
        if (updated) worklist.offer(k1);
        Var r = call.getResult();
        if (r != null) out.put(r, Ret.getOrDefault(callerKey, Sign.UNINIT));
    }
    private Sign idxSign(Exp idx, Map<Var, Sign> in) {
        if (idx instanceof IntLiteral lit) return Sign.vsign(lit.getValue());
        if (idx instanceof Var v) return in.getOrDefault(v, Sign.UNINIT);
        return Sign.TOP;
    }
    private boolean joinArr(Object key, Sign v) { 
        Sign old = arrSigns.getOrDefault(key, Sign.UNINIT);
        Sign New = old.join(v);
        return !New.equals(arrSigns.put(key, New));
    }
    private void reofferArrLoads() {
        for (Stmt load : intArrLoads) {
            JMethod lm = cfgCache.get(load).getMethod();
            for (Ctx cc : allctx.keySet())
                if (allctx.getOrDefault(cc, Set.of()).contains(lm))
                    worklist.offer(new Key(cc, load));
        }
    }
    public SignPhaseResult solve(Map<Object, Set<Integer>> pts, Map<Stmt, Integer> newIds) {
        worklist = new ArrayDeque<>();
        inFacts.clear(); 
        outFacts.clear();
        funIn.clear(); 
        Ret.clear(); 
        From.clear();
        allctx.clear(); 
        fieldSigns.clear(); 
        staticSigns.clear();
        queries.clear();
        cfgCache.clear(); 
        cfgByMethod.clear(); 
        trueSucc.clear(); 
        intFieldLoads.clear();
        arrSigns.clear();
        intArrLoads.clear();
        for (var cls : World.get().getClassHierarchy().applicationClasses().toList())
            for (JField f : cls.getDeclaredFields())
                if (isInt(f.getType())) staticSigns.putIfAbsent(f, Sign.ZERO);
        this.ptsSnapshot = pts;
        this.allocIds = newIds;
		buildAllCFGs();
        CFG<Stmt> cfg = cfgByMethod.get(World.get().getMainMethod());
		Ctx mainCtx = new Ctx(List.of());
        for (Stmt s : cfg) {
			Key k=new Key(mainCtx,s);
            inFacts.put(k, new HashMap<>());
            outFacts.put(k, new HashMap<>());
            worklist.offer(k);
        }
        allctx.computeIfAbsent(mainCtx, x -> new HashSet<>()).add(World.get().getMainMethod());
        while (!worklist.isEmpty()) {
			Key k=worklist.poll();
            Stmt s=k.stmt();
			Ctx c=k.ctx();
            Map<Var, Sign> in = new HashMap<>();
            for (Stmt pre : cfgCache.get(s).getPredsOf(s)) {
				Map<Var, Sign> env = getOutFacts(new Key(c, pre));
                if (pre instanceof If ifs) {
                    var res = compress(ifs, s == trueSucc.get(ifs), env);
                    env = res.orElse(null);
                }
                if (env == null) continue;
                for (Map.Entry<Var, Sign> e : env.entrySet()) {
                    in.merge(e.getKey(), e.getValue(), Sign::join);
                }
            }
			Map<Var, Sign> funin = funIn.get(k);
            if (funin != null) {
                for (Map.Entry<Var, Sign> e : funin.entrySet()) {
                    in.merge(e.getKey(), e.getValue(), Sign::join);
				}
			}
            inFacts.put(k, in);

            Map<Var, Sign> out = new HashMap<>(in);
            if (s instanceof New n && allocIds.containsKey(n)) {
                int h = allocIds.get(n);
                Type t = n.getRValue().getType();
                //if (t instanceof ClassType ct) 
                //    for (JClass cc = ct.getJClass(); cc != null; cc = cc.getSuperClass())
                //        for (JField f : cc.getDeclaredFields())
                //            if (isInt(f.getType()))
                //                fieldSigns.putIfAbsent(new IField(h, f), Sign.ZERO);
                //else 
				if(t instanceof ArrayType at && isInt(at.elementType())) {
                    arrSigns.putIfAbsent(new SAElem0(h), Sign.ZERO);
                    arrSigns.putIfAbsent(new SAElemPos(h), Sign.ZERO);
                }
            }
            if(s instanceof StoreField sf && isInt(sf.getFieldAccess().getFieldRef().resolve().getType())) {
                Var y = (Var)sf.getRValue();
                if (sf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                    JField f = ifa.getFieldRef().resolve();
                    Sign delta = in.getOrDefault(y, Sign.UNINIT);
                    JMethod m = cfgCache.get(s).getMethod();
                    List<Integer> hs = new ArrayList<>(ptsOf(c, ifa.getBase()));
                    //boolean strong = m.getName().equals("<init>") && hs.size() == 1;
                    for(int h: hs) {
                        IField key = new IField(h, f);
						Sign New = fieldSigns.getOrDefault(key, Sign.UNINIT).join(delta);
                        //Sign New = (strong && delta != Sign.UNINIT)? delta : fieldSigns.getOrDefault(key, Sign.UNINIT).join(delta);
                        if(!New.equals(fieldSigns.put(key,New))) {
                            for (Stmt load : intFieldLoads.getOrDefault(f, List.of())) {                                    JMethod lm = cfgCache.get(load).getMethod();  
                                for (Ctx cc : allctx.keySet())
                                    if(allctx.getOrDefault(cc,Set.of()).contains(lm))
                                        worklist.offer(new Key(cc, load));
                            }
                        }
                    }
                } else if (sf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                    JField f = sfa.getFieldRef().resolve();
                    Sign delta = in.getOrDefault(y, Sign.UNINIT);
                    Sign old = staticSigns.getOrDefault(f, Sign.UNINIT);
                    Sign New = old.join(delta);
                    if(!New.equals(old)) {
                        staticSigns.put(f,New);
                        for (Stmt load : intFieldLoads.getOrDefault(f, List.of())) {
                            JMethod lm = cfgCache.get(load).getMethod();  
                            for (Ctx cc : allctx.keySet())
                                if(allctx.getOrDefault(cc,Set.of()).contains(lm))
                                    worklist.offer(new Key(cc, load));
                        }
                    }
                }
            } else if(s instanceof LoadField lf && isInt(lf.getFieldAccess().getFieldRef().resolve().getType())) {
                Var x = (Var)lf.getLValue();
                if (lf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                    JField f = ifa.getFieldRef().resolve();
                    Sign acc = Sign.UNINIT;
                    for(int h : ptsOf(c, ifa.getBase())) {
						Sign v = fieldSigns.getOrDefault(new IField(h, f), Sign.UNINIT);
                        if (!ctorWritten.contains(f)) v = v.join(Sign.ZERO);
                        acc = acc.join(v);
					}
                    out.put(x, acc);
                } else if (lf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                    JField f = sfa.getFieldRef().resolve();
                    out.put(x, staticSigns.getOrDefault(f, Sign.UNINIT));
                } 
            } else if (s instanceof StoreArray sa && isInt(((Var) sa.getRValue()).getType())) {
                Var base = sa.getArrayAccess().getBase();
                Sign idx = idxSign(sa.getArrayAccess().getIndex(), in);
                Sign v = in.getOrDefault((Var) sa.getRValue(), Sign.UNINIT);
                for (int h : new ArrayList<>(ptsOf(c, base))) {
                    boolean grew = switch (idx) {
                        case ZERO -> joinArr(new SAElem0(h), v);
                        case POS  -> joinArr(new SAElemPos(h), v);
                        default   -> joinArr(new SAElem0(h), v) | joinArr(new SAElemPos(h), v);
                    };
                    if (grew) reofferArrLoads();
                }
            }
            else if (s instanceof LoadArray la && isInt(((Var) la.getLValue()).getType())) {
                Var base = la.getArrayAccess().getBase();
                Sign idx = idxSign(la.getArrayAccess().getIndex(), in);
                Sign acc = Sign.UNINIT;
                for (int h : ptsOf(c, base)) {
                    switch (idx) {
                        case ZERO -> acc = acc.join(arrSigns.getOrDefault(new SAElem0(h), Sign.UNINIT));
                        case POS  -> acc = acc.join(arrSigns.getOrDefault(new SAElemPos(h), Sign.UNINIT));
                        default   -> acc = acc.join(arrSigns.getOrDefault(new SAElem0(h), Sign.UNINIT)).join(arrSigns.getOrDefault(new SAElemPos(h), Sign.UNINIT));
                    }
                }
                out.put((Var) la.getLValue(), acc);
            }
            else if (s instanceof AssignStmt<?, ?> assign && assign.getLValue() instanceof Var v) {
                out.put(v, eval(assign.getRValue(), in));
            }
			else if (s instanceof Invoke call) {
                var ref = call.getInvokeExp().getMethodRef();
				if (!ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) {
                    if (call.getInvokeExp() instanceof InvokeInstanceExp iie) {
                        if(call.isSpecial()) {
							var callee = ref.resolve();
                			if (callee != null && callee.getIR() != null)
                    			bindCall(callee, call, c, iie.getBase(), k, in, out);
						}
						else 
							for (JMethod callee : Cha.targets(iie)) 
        	                    bindCall(callee, call, c, iie.getBase(), k, in, out);
                    } else {
                        JMethod callee = ref.resolve();
                        Var recv = call.getInvokeExp() instanceof InvokeInstanceExp i2 ? i2.getBase() : null;
                        if (callee != null && callee.getIR() != null)
                            bindCall(callee, call, c, recv, k, in, out);
                    }
                }
			}
			else if (s instanceof Return ret) { 
				Key k1=From.get(c); 
				if(k1 != null) {
                    Sign old=Ret.getOrDefault(k1, Sign.UNINIT);
					Var rvVar = ret.getValue();
                    Sign delta =(rvVar!= null)?in.getOrDefault(rvVar,Sign.UNINIT):Sign.UNINIT;
                    Sign New = old.join(delta);
                    if(!New.equals(old)) {
						Ret.put(k1,New);
						worklist.offer(k1);
					}
				}
			}
            if (!out.equals(getOutFacts(k))) {
                outFacts.put(k, out);
                for (Stmt succ : cfgCache.get(s).getSuccsOf(s)) {
					worklist.offer(new Key(c,succ));
				}
            }
        }

        /*for (Stmt s : cfg) if (s instanceof Invoke call) {
            var ref = call.getInvokeExp().getMethodRef();
            if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                    && ref.getName().equals("testSign")) {
                int id = ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
                Var x = (Var) call.getInvokeExp().getArg(1);
                result.sign(id, inFacts.get(s).getOrDefault(x, Sign.TOP).text);
            }
        }*/

        for (Invoke call : queries) {
			int id = ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
            Var x = (Var) call.getInvokeExp().getArg(1);
            Sign acc = null;
            for (Map.Entry<Key, Map<Var, Sign>> e : inFacts.entrySet())
                if (e.getKey().stmt() == call)
                    acc = (acc == null)?e.getValue().getOrDefault(x, Sign.UNINIT):acc.join(e.getValue().getOrDefault(x, Sign.UNINIT));
            if(acc==null||acc==Sign.UNINIT) acc=Sign.TOP;
			result.sign(id, acc.text);
        }
        Map<Key, Sign> indexsign = new HashMap<>();
        for(Key k: inFacts.keySet()) {
            Stmt s = k.stmt();
            Exp idx = null;
            if(s instanceof StoreArray sa) idx = sa.getArrayAccess().getIndex();
            else if(s instanceof LoadArray la) idx = la.getArrayAccess().getIndex();
            else continue;
            Sign sg = (idx instanceof IntLiteral lit) ? Sign.vsign(lit.getValue()):inFacts.get(k).getOrDefault((Var)idx, Sign.UNINIT);
            indexsign.put(k, (sg == Sign.UNINIT) ? Sign.TOP : sg);
        }
        Map<RKey, Set<Stmt>> reachable = new HashMap<>();
        for (var e : allctx.entrySet()) {
            Ctx c = e.getKey();
            for(JMethod m : e.getValue()) {
                Set<Stmt> r = new HashSet<>();
                Deque<Stmt> q = new ArrayDeque<>();
                q.offer(cfgByMethod.get(m).getEntry());
                while (!q.isEmpty()) {
                    Stmt u = q.poll();
                    if (!r.add(u)) continue;
                    for (Stmt v : cfgCache.get(u).getSuccsOf(u)) {
                        if (u instanceof If ifs) {
                            Map<Var, Sign> env = outFacts.get(new Key(c, ifs));
                            boolean isTrue = v == trueSucc.get(ifs);
                            if (env != null && compress(ifs, isTrue, env).isEmpty()) continue;
                        }
                        q.offer(v);
                    }
                }
                reachable.put(new RKey(m, c), r);
            }
        }
        return new SignPhaseResult(reachable, indexsign);
    }
    private Sign eval(Object rv, Map<Var, Sign> in) {
        if (rv instanceof IntLiteral lit) return Sign.vsign(lit.getValue());
        if (rv instanceof Var var) return in.getOrDefault(var, Sign.UNINIT);
        if (rv instanceof NegExp neg)      
            return in.getOrDefault(neg.getOperand(), Sign.UNINIT).neg();
        if (rv instanceof ArrayLengthExp) return Sign.NONNEG; 
        if (rv instanceof BinaryExp b && b.getOperator() instanceof ArithmeticExp.Op op) {
            Sign l = in.getOrDefault(b.getOperand1(), Sign.UNINIT);
            Sign r = in.getOrDefault(b.getOperand2(), Sign.UNINIT);
            return switch (op) {
                case ADD -> l.add(r);
                case SUB -> l.sub(r);
                case MUL -> l.mul(r);
                case DIV -> l.div(r);
                case REM -> l.rem(r);
            };
        }
        return Sign.UNINIT;  
    }
    public CourseResult result() { 
        return result; 
    }
}