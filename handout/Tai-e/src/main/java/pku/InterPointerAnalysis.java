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

import javax.management.Query;

public class InterPointerAnalysis {

	private record IField(int h, JField f) {
	}

	private record AElem(int h) {
	}

	private final CourseResult result;

	private record Query(int id, JMethod m, Var x) {
	}

	private final Map<Object, Set<Integer>> pointers = new HashMap<>();
	private final Map<Stmt, Integer> newIds = new HashMap<>();
	private final List<Query> queries = new ArrayList<>();

	public record Ctx(List<Invoke> sites) {
		public Ctx insert(Invoke site) {
			var Sites = new ArrayList<>(sites);
			Sites.add(site);
			if (Sites.size() > 2)
				Sites.remove(0);
			return new Ctx(List.copyOf(Sites));
		}
	}

	public record LVar(Ctx c, Var v) {
	}

	public record LRet(Ctx c, JMethod m) {
	}

	public InterPointerAnalysis(CourseResult result) {
		this.result = result;
	}

	private Set<Integer> of(Object key) {
		return pointers.computeIfAbsent(key, k -> new TreeSet<>());
	}

	private static int idOf(Invoke call) {
		return ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
	}

	private final Map<JMethod, Set<Ctx>> active = new HashMap<>();

	private JMethod entryOverride;

	public void setEntry(JMethod m) {
		this.entryOverride = m;
	}

	public void solve() {
		Ctx mainCtx = new Ctx(List.of());
		JMethod mainMethod = entryOverride != null ? entryOverride : World.get().getMainMethod();
		active.computeIfAbsent(mainMethod, k -> new HashSet<>()).add(mainCtx);
		IR ir = mainMethod.getIR();
		for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
			if (cls.getName().equals("benchmark.internal.Benchmark"))
				continue;
			for (JMethod m : cls.getDeclaredMethods()) {
				if (m.isAbstract() || m.isNative())
					continue;
				List<Stmt> stmts = m.getIR().getStmts();
				for (int i = 0; i < stmts.size(); i++) {
					Stmt s = stmts.get(i);
					if (s instanceof Invoke call) {
						var ref = call.getInvokeExp().getMethodRef();
						if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) {
							switch (ref.getName()) {
								case "alloc" -> {
									int j = i + 1;
									while (j < stmts.size() && !(stmts.get(j) instanceof New))
										j++;
									if (j < stmts.size())
										newIds.put(stmts.get(j), idOf(call));
								}
								case "test" ->
									queries.add(new Query(idOf(call), m, (Var) call.getInvokeExp().getArg(1)));
							}
						}
					}
				}
			}
		}
		// 未被 Benchmark.alloc 标记的 New 发内部负 id
		int negId = -1;
		for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
			for (JMethod m : cls.getDeclaredMethods()) {
				if (m.isAbstract() || m.isNative())
					continue;
				for (Stmt s : m.getIR().getStmts()) {
					if (s instanceof New && !newIds.containsKey(s))
						newIds.put(s, negId--);
				}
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
			// for (Stmt s : stmts) changed |= apply(s);
		}
		for (Query q : queries) {
			Set<Integer> acc = new TreeSet<>();
			for (Ctx c : active.getOrDefault(q.m(), Set.of()))
				acc.addAll(pointers.getOrDefault(new LVar(c, q.x()), Set.of()));
			result.pointsTo(q.id(), acc);
		}
	}

	private boolean apply(Ctx c, Stmt s, JMethod m) {
		boolean changed = false;
		if (s instanceof New n && newIds.containsKey(s)) {
			changed |= of(new LVar(c, n.getLValue())).add(newIds.get(s));
		} else if (s instanceof Copy copy) {
			changed |= of(new LVar(c, copy.getLValue())).addAll(of(new LVar(c, copy.getRValue())));
		} else if (s instanceof StoreField sf) {
			Var y = (Var) sf.getRValue();
			if (sf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
				JField f = ifa.getFieldRef().resolve();
				for (int h : new ArrayList<>(of(new LVar(c, ifa.getBase()))))
					changed |= of(new IField(h, f)).addAll(of(new LVar(c, y)));
			} else if (sf.getFieldAccess() instanceof StaticFieldAccess sfa) {
				changed |= of(sfa.getFieldRef().resolve()).addAll(of(new LVar(c, y)));
			}
		} else if (s instanceof LoadField lf) {
			Var x = (Var) lf.getLValue();
			if (lf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
				Var y = ifa.getBase();
				JField f = ifa.getFieldRef().resolve();
				for (int h : new ArrayList<>(of(new LVar(c, y))))
					changed |= of(new LVar(c, x)).addAll(of(new IField(h, f)));
			} else if (lf.getFieldAccess() instanceof StaticFieldAccess sfa) {
				changed |= of(new LVar(c, x)).addAll(of(sfa.getFieldRef().resolve()));
			}

		} else if (s instanceof StoreArray sa) {
			Var a = sa.getArrayAccess().getBase();
			Var y = (Var) sa.getRValue();
			for (int h : new ArrayList<>(of(new LVar(c, a))))
				changed |= of(new AElem(h)).addAll(of(new LVar(c, y)));

		} else if (s instanceof LoadArray la) {
			Var a = la.getArrayAccess().getBase();
			Var x = (Var) la.getLValue();
			for (int h : new ArrayList<>(of(new LVar(c, a))))
				changed |= of(new LVar(c, x)).addAll(of(new AElem(h)));
		} else if (s instanceof Return ret) {
			if (ret.getValue() != null)
				changed |= of(new LRet(c, m)).addAll(of(new LVar(c, ret.getValue())));
		} else if (s instanceof Invoke call) {
			changed |= applyInvoke(call, m, c);
		}
		return changed;
	}

	private boolean applyInvoke(Invoke call, JMethod m, Ctx c) {
		boolean changed = false;
		var ref = call.getInvokeExp().getMethodRef();
		if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark"))
			return false;
		Set<JMethod> targets = new HashSet<>();
		Var This = null;
		if (call.getInvokeExp() instanceof InvokeInstanceExp iie) {
			This = iie.getBase();
			if (call.isSpecial())
				targets.add(ref.resolve());
			else
				targets = chaTargets(iie);
		} else {
			if (ref.resolve() != null)
				targets.add(ref.resolve());
		}
		for (JMethod t : targets) {
			IR ir = t.getIR();
			Ctx c1 = c.insert(call);
			if (active.computeIfAbsent(t, k -> new HashSet<>()).add(c1))
				changed = true;
			if (This != null && ir.getThis() != null)
				changed |= of(new LVar(c1, ir.getThis())).addAll(of(new LVar(c, This)));
			var args = call.getInvokeExp().getArgs();
			var params = ir.getParams();
			for (int i = 0; i < args.size(); i++)
				changed |= of(new LVar(c1, params.get(i))).addAll(of(new LVar(c, args.get(i))));
			Var r = call.getResult();
			if (r != null)
				changed |= of(new LVar(c, r)).addAll(of(new LRet(c1, t)));
		}
		return changed;
	}

	private Set<JMethod> chaTargets(InvokeInstanceExp iie) {
		JClass declared = ((ClassType) iie.getBase().getType()).getJClass();
		Subsignature sub = iie.getMethodRef().getSubsignature();
		Set<JMethod> targets = new HashSet<>();
		for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
			if (cls.isAbstract() || !assignable(cls, declared))
				continue;
			for (JClass k = cls; k != null; k = k.getSuperClass()) {
				JMethod mm = k.getDeclaredMethod(sub);
				if (mm != null) {
					if (!mm.isAbstract())
						targets.add(mm);
					break;
				}
			}
		}
		return targets;
	}

	private boolean assignable(JClass c, JClass d) {
		Deque<JClass> q = new ArrayDeque<>();
		q.offer(c);
		while (!q.isEmpty()) {
			JClass x = q.poll();
			if (x == d)
				return true;
			if (x.getSuperClass() != null)
				q.offer(x.getSuperClass());
			q.addAll(x.getInterfaces());
		}
		return false;
	}

	public Set<Integer> ptsOfVar(Var v) {
		Set<Integer> acc = new TreeSet<>();
		pointers.forEach((k, s) -> {
			if (k instanceof LVar lv && lv.v().equals(v))
				acc.addAll(s);
		});
		return acc;
	}

	public Set<Integer> ptsOfRet(JMethod m) {
		Set<Integer> acc = new TreeSet<>();
		pointers.forEach((k, s) -> {
			if (k instanceof LRet lr && lr.m().equals(m))
				acc.addAll(s);
		});
		return acc;
	}

	public Map<Stmt, Integer> getNewIds() {
		return newIds;
	}
}