package pku.heapse;

import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.BooleanFormulaManager;
import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import org.sosy_lab.java_smt.api.Model;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.ir.exp.NewExp;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NewMultiArray;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.NullLiteral;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.language.type.IntType;
import pascal.taie.language.classes.ClassHierarchy;
import java.math.BigInteger;
import java.nio.file.Files;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import javax.management.RuntimeErrorException;

import pku.heapse.SymbolicHeap.AStore;
import pku.InterPointerAnalysis;
import pku.CourseResult;

public class HeapSE extends ProgramAnalysis<Void> {
	public static final String ID = "pku-se";

	private static final int LOOP_UNROLL = 64;
	private static final int CALL_DEPTH = 4;
	private static final long INPUT_MIN = -10000;
	private static final long INPUT_MAX = 10000;

	public HeapSE(AnalysisConfig config) {
		super(config);
	}

	private PtaOracle ptaOracle;
	private int DRN = 0;
	private static final boolean PTA_DEPTH_RECOVERY = true; // 评测关，实验开
	// ---------- 求解器 ----------
	private IntegerFormulaManager imgr;
	private BooleanFormulaManager bmgr;
	private ProverEnvironment prover;

	// ---------- 入口符号 ----------
	private final List<IntegerFormula> alphas = new ArrayList<>();

	// ---------- 结果----------
	private final Map<Integer, List<BigInteger>> solutions = new HashMap<>();
	private final Set<Integer> allIds = new TreeSet<>();
	private final List<String> npeReports = new ArrayList<>();

	// ---------- 循环结构缓存 ----------
	private final Map<IR, LoopInfo> loopCache = new IdentityHashMap<>();

	private record Edge(Stmt from, Stmt to) {
	}

	/** 一个方法的循环结构信息 */
	private static class LoopInfo {
		final Set<Edge> backEdges = new HashSet<>();
		final Set<Stmt> headers = new HashSet<>();
		final Map<Stmt, Set<Stmt>> bodyOf = new HashMap<>();
	}

	/** 调用栈帧 */
	private static class Frame {
		final IR ir;
		final List<Stmt> stmts;
		final Map<Stmt, Integer> index;
		int pc;
		Map<Var, Value> env;
		final Var retVar;

		private Frame(IR ir, List<Stmt> stmts, Map<Stmt, Integer> index,
				Map<Var, Value> env, Var retVar) {
			this.ir = ir;
			this.stmts = stmts;
			this.index = index;
			this.env = env;
			this.retVar = retVar;
		}

		Frame(IR ir, Map<Var, Value> env, Var retVar) {
			this(ir, ir.getStmts(), new IdentityHashMap<>(), env, retVar);
			for (int i = 0; i < stmts.size(); i++)
				index.put(stmts.get(i), i);
		}

		Frame copy() {
			Frame f = new Frame(ir, stmts, index, new HashMap<>(env), retVar);
			f.pc = this.pc;
			return f;
		}
	}

	/** 一条执行路径的状态 */
	private static class State {
		Deque<Frame> stack = new ArrayDeque<>();
		List<BooleanFormula> pc = new ArrayList<>();
		Map<Stmt, Integer> loopCnt = new HashMap<>();
		SymbolicHeap heap;

		State copy() {
			State t = new State();
			for (Frame fr : this.stack)
				t.stack.addLast(fr.copy());
			t.pc = new ArrayList<>(this.pc);
			t.loopCnt = new HashMap<>(this.loopCnt);
			t.heap = this.heap.copy();
			return t;
		}
	}

	@Override
	public Void analyze() {
		try {
			run();
		} catch (Exception e) {
			throw new RuntimeException(e);
		}
		return null;
	}

	private void run() throws Exception {
		collectReachIds();

		String className = World.get().getOptions().getInputClasses().get(0);
		JClass entryClass = World.get().getClassHierarchy().getClass(className);
		if (entryClass == null)
			throw new IllegalStateException("entry class not found: " + className);
		JMethod entry = findEntryMethod(entryClass);
		InterPointerAnalysis pta = new InterPointerAnalysis(new CourseResult());
		pta.setEntry(entry);
		pta.solve();
		//System.out.println("[PTA] solve done, newIds=" + pta.getNewIds().size());
		ptaOracle = new PtaOracle(pta);
		// System.out.println("[ENTRY] " + entry);
		try (SolverContext context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
			var fm = context.getFormulaManager();
			imgr = fm.getIntegerFormulaManager();
			bmgr = fm.getBooleanFormulaManager();
			try (ProverEnvironment pe = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
				prover = pe;
				// System.out.println("[EXPL] start");
				try {
					explore(entry);
					// System.out.println("[EXPL] done");
				} catch (Throwable t) {
					// System.out.println("[EXPL] crashed:");
					t.printStackTrace(System.out);
				}
			}
		}

		List<String> lines = new ArrayList<>();
		for (Integer id : allIds) {
			List<BigInteger> sol = solutions.get(id);
			if (sol == null) {
				lines.add(id + ": unreachable");
			} else {
				lines.add(id + ": " + sol.stream()
						.map(BigInteger::toString).collect(Collectors.joining(" ")));
			}
		}
		Files.write(World.get().getOptions().getOutputFile().toPath(), lines);
		if (!npeReports.isEmpty()) {
			System.out.println("=== NPE report ===");
			npeReports.forEach(r -> System.out.println("  " + r));
		}
	}

	private void collectReachIds() {
		World.get().getClassHierarchy().applicationClasses().forEach(c -> {
			if (!c.getName().startsWith("benchmark."))
				c.getDeclaredMethods().forEach(m -> {
					if (!m.isAbstract() && !m.isNative())
						for (var stmt : m.getIR()) {
							if (stmt instanceof Invoke invoke) {
								var exp = invoke.getInvokeExp();
								if (exp.getMethodRef().getDeclaringClass().getName()
										.equals("benchmark.internal.Benchmark")
										&& exp.getMethodRef().getName().equals("reach"))
									allIds.add(((IntLiteral) exp.getArg(0).getConstValue()).getValue());
							}
						}
				});
		});
	}

	private JMethod findEntryMethod(JClass cls) {
		String n = cls.getName();
		String simple = n.substring(Math.max(n.lastIndexOf('.'), n.lastIndexOf('$')) + 1);
		for (JMethod m : cls.getDeclaredMethods())
			if (m.isStatic() && m.getName().equals(simple))
				return m;
		throw new IllegalStateException("entry method " + simple + " not found in " + n);
	}

	private void explore(JMethod entry) {
		IR entryIR = entry.getIR();
		Map<Var, Value> env0 = new HashMap<>();
		State init = new State();
		init.heap = new SymbolicHeap(imgr);
		List<Var> params = entryIR.getParams();
		for (int i = 0; i < params.size(); i++) {
			IntegerFormula a = imgr.makeVariable("alpha_" + i);
			alphas.add(a);
			env0.put(params.get(i), new IntValue(a));
			init.pc.add(imgr.greaterOrEquals(a, imgr.makeNumber(INPUT_MIN)));
			init.pc.add(imgr.lessOrEquals(a, imgr.makeNumber(INPUT_MAX)));
		}
		init.stack.push(new Frame(entryIR, env0, null));

		Deque<State> worklist = new ArrayDeque<>();
		worklist.push(init);
		// int steps = 0;
		while (!worklist.isEmpty()) {
			// if (++steps % 500 == 0) System.out.println("[LOOP] steps=" + steps + "
			// worklist=" + worklist.size());
			if (solutions.keySet().containsAll(allIds))
				return;
			step(worklist.pop(), worklist);
		}
	}

	/** 右值 → Value：引用表达式直传/兜底 null，int 走 eval */
	private Value valueOf(Exp e, Map<Var, Value> env) {
		if (e instanceof NullLiteral)
			return new RefValue(Set.of(), true);
		if (e instanceof Var v && !(v.getType() instanceof IntType))
			return env.getOrDefault(v, new RefValue(Set.of(), true)); // 引用变量没值 = 未初始化 = null
		return new IntValue(eval(e, env));
	}

	private RefValue deref(Var baseVar, Stmt at, State s, Frame f) {
		RefValue raw = (RefValue) f.env.get(baseVar);
		if (raw == null) {
			System.out.println("[WARN] unbound ref var, treated as null: " + at);
			raw = new RefValue(Set.of(), true);
		}
		if (raw.objs().isEmpty() && raw.mayNull() && ptaOracle != null) {
			Set<Obj> recovered = ptaOracle.lookup(baseVar);
			if (!recovered.isEmpty())
				raw = new RefValue(recovered, true);
		}
		if (raw.mayNull()) {
			List<BigInteger> sol = solve(s.pc);
			String in = (sol == null) ? "?" : sol.toString();
			if (raw.objs().isEmpty())
				npeReports.add("[must-NPE] " + at + " | inputs: " + in);
			else
				npeReports.add("[may-NPE] " + at + " | inputs: " + in);
		}
		RefValue refined = raw.withoutNull();
		return refined.objs().isEmpty() ? null : refined;
	}

	private RefValue refOf(Exp e, Map<Var, Value> env) {
		if (e instanceof Var v)
			return (RefValue) env.getOrDefault(v, new RefValue(Set.of(), true));
		return new RefValue(Set.of(), true);
	}

	private void step(State s, Deque<State> worklist) {

		Frame f = s.stack.peek();
		Stmt stmt = f.stmts.get(f.pc);
		// System.out.println("[STEP] " + f.ir.getMethod().getName() + " | " + stmt);
		if (stmt instanceof If iff) {
			ConditionExp ce = iff.getCondition();
			Stmt target = iff.getTarget();
			Stmt fall = f.stmts.get(f.pc + 1);
			if (!(ce.getOperand1().getType() instanceof IntType)
					&& (ce.getOperator() == ConditionExp.Op.EQ || ce.getOperator() == ConditionExp.Op.NE)) {
				boolean iseq = (ce.getOperator() == ConditionExp.Op.EQ);
				Var v1 = ce.getOperand1(), v2 = ce.getOperand2();
				RefValue ra = refOf(v1, f.env);
				RefValue rb = refOf(v2, f.env);
				Set<Obj> inter = new HashSet<>(ra.objs());
				Boolean v = null;
				inter.retainAll(rb.objs());
				boolean nullOverlap = ra.mayNull() && rb.mayNull();
				if (inter.isEmpty() && !nullOverlap)
					v = Boolean.FALSE;
				boolean bothSingletonSame = ra.objs().size() == 1 && rb.objs().size() == 1 && inter.size() == 1
						&& !ra.mayNull() && !rb.mayNull();
				boolean bothNullOnly = ra.objs().isEmpty() && rb.objs().isEmpty() && nullOverlap;
				if (bothSingletonSame || bothNullOnly)
					v = Boolean.TRUE;
				if (v != null) {
					branchTo(s, f, stmt, ((v == Boolean.TRUE) == iseq) ? target : fall, bmgr.makeTrue(), worklist);
					return;
				}
				RefValue refined = new RefValue(inter, ra.mayNull() && rb.mayNull());
				State t = s.copy();
				Frame ef = t.stack.peek();
				ef.env.put(v1, refined);
				ef.env.put(v2, refined);
				branchTo(t, ef, iff, iseq ? target : fall, bmgr.makeTrue(), worklist);
				branchTo(s, f, iff, iseq ? fall : target, bmgr.makeTrue(), worklist);
				return;
			}
			BooleanFormula cond = evalCondition(iff.getCondition(), f.env);
			State t = s.copy();
			branchTo(t, t.stack.peek(), stmt, target, cond, worklist);
			branchTo(s, f, stmt, fall, bmgr.not(cond), worklist);
			return;
		}
		if (stmt instanceof Goto g) {
			if (!allowed(s, f, stmt, g.getTarget()))
				return;
			applyTransit(s, f, stmt, g.getTarget());
			f.pc = f.index.get(g.getTarget());
			worklist.push(s);
			return;
		}
		if (stmt instanceof Return ret) {
			Frame done = s.stack.pop();
			if (s.stack.isEmpty())
				return;
			if (ret.getValue() != null && done.retVar != null) {
				Value v = valueOf(ret.getValue(), done.env); // 原样传递，RefValue 不再被毁
				if (v == null && ret.getValue().getType() instanceof IntType) {
					v = new IntValue(eval(ret.getValue(), done.env)); // int 常量等走老路
				}
				if (v != null) {
					s.stack.peek().env.put(done.retVar, v);
				}
			}
			worklist.push(s);
			return;
		}
		if (stmt instanceof Invoke invoke) {
			handleInvoke(s, f, stmt, invoke, worklist);
			return;
		}
		if (stmt instanceof New n) {
			NewExp rhs = n.getRValue();
			Obj o = new Obj(n, rhs.getType());
			if (rhs instanceof NewArray na) {
				s.heap.setArrayLen(o, new IntValue(eval(na.getLength(), f.env)));
			} else if (rhs instanceof NewMultiArray) {
				System.out.println("[WARN] newmultiarray not supported: " + n);
			}
			// NewInstance 与数组共用：对象身份就是分配点
			f.env.put(n.getLValue(), new RefValue(Set.of(o), false));
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof LoadArray la) {
			ArrayAccess aa = la.getRValue();
			RefValue base = deref(aa.getBase(), la, s, f);
			if (base == null)
				return;
			IntValue idx = new IntValue(eval(aa.getIndex(), f.env));
			Type elemType = ((ArrayType) aa.getBase().getType()).elementType();
			Value acc = null;
			for (Obj o : base.objs()) {
				Value v = s.heap.readArray(o, idx, elemType,
						(a, b) -> mustEqual(s, a, b),
						(a, b) -> mustDiffer(s, a, b));
				acc = (acc == null) ? v : Values.join(acc, v, imgr);
			}
			f.env.put(la.getLValue(), acc);
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof StoreArray sa) {
			ArrayAccess aa = sa.getLValue();
			RefValue base = deref(aa.getBase(), sa, s, f);
			if (base == null)
				return;
			IntValue idx = new IntValue(eval(aa.getIndex(), f.env));
			Value rhs = new IntValue(eval(sa.getRValue(), f.env)); // 现阶段只测 int[]
			for (Obj o : base.objs())
				s.heap.appendStore(o, new AStore(idx, rhs));
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof Copy c) {
			f.env.put(c.getLValue(), valueOf(c.getRValue(), f.env));
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof LoadField lf) {
			FieldAccess fa = lf.getRValue();
			if (fa instanceof StaticFieldAccess sfa) {
				f.env.put(lf.getLValue(), s.heap.readStatic(sfa.getFieldRef().resolve()));
			} else {
				InstanceFieldAccess ifa = (InstanceFieldAccess) fa;
				RefValue base = deref(ifa.getBase(), lf, s, f);
				if (base == null)
					return;
				JField jf = ifa.getFieldRef().resolve();
				Value acc = null;
				for (Obj o : base.objs()) {
					Value v = s.heap.readField(o, jf);
					acc = (acc == null) ? v : Values.join(acc, v, imgr);
				}
				f.env.put(lf.getLValue(), acc);
			}
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof StoreField sf) {
			FieldAccess fa = sf.getLValue();
			if (fa instanceof StaticFieldAccess sfa) {
				s.heap.writeStatic(sfa.getFieldRef().resolve(), valueOf(sf.getRValue(), f.env));
			} else {
				InstanceFieldAccess ifa = (InstanceFieldAccess) fa;
				RefValue base = deref(ifa.getBase(), sf, s, f);
				if (base == null)
					return;
				JField jf = ifa.getFieldRef().resolve();
				Value rhs = valueOf(sf.getRValue(), f.env);
				boolean strong = base.objs().size() == 1; // 单对象 → 强更新
				for (Obj o : base.objs())
					s.heap.writeField(o, jf, rhs, strong);
			}
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (stmt instanceof DefinitionStmt<?, ?> def) {
			if (def.getLValue() instanceof Var lhs && lhs.getType() instanceof IntType) {
				f.env.put(lhs, new IntValue(eval(def.getRValue(), f.env))); // 恢复旧行为
			} else if (def.getLValue() instanceof Var lhs && def.getRValue() instanceof NullLiteral) {
				f.env.put(lhs, new RefValue(Set.of(), true));
			} else {
				System.out.println("[WARN] unhandled DefinitionStmt: "
						+ def.getClass().getSimpleName() + " | " + def);
			}
		}
		fallThrough(s, f, stmt, worklist);
	}

	/** PC ⊢ a=b ? ⟺ pc ∧ a≠b 不可满足 */
	private boolean mustEqual(State s, IntValue a, IntValue b) {
		return queryUnsat(s, bmgr.not(imgr.equal(a.formula(), b.formula())));
	}

	/** PC ⊢ a≠b ? ⟺ pc ∧ a=b 不可满足 */
	private boolean mustDiffer(State s, IntValue a, IntValue b) {
		return queryUnsat(s, imgr.equal(a.formula(), b.formula()));
	}

	private boolean queryUnsat(State s, BooleanFormula q) {
		try {
			prover.push();
			try {
				for (BooleanFormula c : s.pc)
					prover.addConstraint(c);
				prover.addConstraint(q);
				return prover.isUnsat();
			} finally {
				prover.pop();
			}
		} catch (Exception e) {
			throw new RuntimeException(e);
		}
	}

	private void fallThrough(State s, Frame f, Stmt cur, Deque<State> worklist) {
		if (f.pc + 1 >= f.stmts.size()) {
			s.stack.pop();
			if (!s.stack.isEmpty())
				worklist.push(s);
			return;
		}
		Stmt next = f.stmts.get(f.pc + 1);
		if (!allowed(s, f, cur, next))
			return;
		applyTransit(s, f, cur, next);
		f.pc++;
		worklist.push(s);
	}

	private void branchTo(State s, Frame f, Stmt from, Stmt to, BooleanFormula cond, Deque<State> worklist) {
		if (!allowed(s, f, from, to))
			return;
		applyTransit(s, f, from, to);
		f.pc = f.index.get(to);
		s.pc.add(cond);
		if (feasible(s.pc))
			worklist.push(s);
	}

	private void handleVirtual(Invoke invoke, State s, Frame f, Deque<State> worklist) {
		InvokeInstanceExp exp = (InvokeInstanceExp) invoke.getInvokeExp();
		Var baseVar = exp.getBase();

		// 统一走 deref()：必然/可能 NPE 自动记录，返回 null 表示路径截断
		RefValue recv = deref(baseVar, invoke, s, f);
		if (recv == null)
			return;

		ClassHierarchy cha = World.get().getClassHierarchy();
		boolean pushed = false;

		for (Obj o : recv.objs()) {
			if (!(o.type() instanceof ClassType ct))
				continue; // 数组对象没有虚方法，跳过
			JMethod callee = cha.dispatch(ct, exp.getMethodRef());
			if (callee == null || callee.isAbstract() || callee.isNative())
				continue;
			if (!callee.getDeclaringClass().isApplication())
				continue;

			IR calleeIR = callee.getIR();
			State ns = s.copy(); // 每个目标分叉一个 State
			ns.stack.peek().pc++;
			Map<Var, Value> calleeEnv = new HashMap<>();
			// 路径敏感的关键：this 精确绑定到这一个对象
			calleeEnv.put(calleeIR.getThis(), new RefValue(Set.of(o), false));
			List<Var> params = calleeIR.getParams();
			List<Var> args = exp.getArgs();
			for (int i = 0; i < params.size() && i < args.size(); i++) {
				Value v = valueOf(args.get(i), f.env);
				if (v != null)
					calleeEnv.put(params.get(i), v);
			}
			ns.stack.push(new Frame(calleeIR, calleeEnv, invoke.getResult()));
			worklist.push(ns); // Deque<State>：推新 State
			pushed = true;
		}

		if (!pushed) {
			// 所有目标都被过滤（如调进 JDK），按无副作用处理：返回值绑默认
			Var lhs = invoke.getResult();
			if (lhs != null)
				f.env.put(lhs, s.heap.defaultOf(lhs.getType()));
			fallThrough(s, f, invoke, worklist);
		}
	}

	private void handleInvoke(State s, Frame f, Stmt stmt, Invoke invoke, Deque<State> worklist) {
		InvokeExp exp = invoke.getInvokeExp();
		String declClass = exp.getMethodRef().getDeclaringClass().getName();
		String mName = exp.getMethodRef().getName();

		if (declClass.equals("benchmark.internal.Benchmark")) {
			if (mName.equals("reach")) {
				int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
				if (!solutions.containsKey(id)) {
					List<BigInteger> sol = solve(s.pc);
					if (sol != null)
						solutions.put(id, sol);
				}
			}
			fallThrough(s, f, stmt, worklist);
			return;
		}
		if (s.stack.size() - 1 >= CALL_DEPTH) {
			if (PTA_DEPTH_RECOVERY) {
				Var ret = invoke.getResult();
				if (ret != null) {
					if (ret.getType() instanceof IntType) {
						f.env.put(ret, new IntValue(imgr.makeVariable("depthret_" + (DRN++))));
					} else {
						Set<Obj> objs = ptaOracle != null
								? ptaOracle.lookupRet(exp.getMethodRef().resolve())
								: Set.of();
						for (Obj o : objs) {
							if (o.type() instanceof ClassType ct) {
								for (JField fld : ct.getJClass().getDeclaredFields()) {
									if (fld.isStatic())
										continue;
									if (fld.getType() instanceof IntType) {
										s.heap.writeField(o, fld, new IntValue(imgr.makeVariable("ptafld_" + (DRN++))), false);
									}
									// 引用字段先不填，读出时走 unbound/may-null 逻辑
								}
							}
						}
						f.env.put(ret, new RefValue(objs, true));
					}
				}
				fallThrough(s, f, invoke, worklist);
			}
			return;
		}

		if (!invoke.isStatic() && !invoke.isSpecial()) {
			handleVirtual(invoke, s, f, worklist);
			return;
		}

		JMethod callee = exp.getMethodRef().resolve();
		if (callee == null || callee.isAbstract() || callee.isNative() || !callee.getDeclaringClass().isApplication()) {
			fallThrough(s, f, stmt, worklist);
			return;
		}

		IR calleeIR = callee.getIR();
		Map<Var, Value> calleeEnv = new HashMap<>();
		if (!invoke.isStatic()) {
			Value thisVal = f.env.get(((InvokeInstanceExp) exp).getBase());
			if (thisVal != null)
				calleeEnv.put(calleeIR.getThis(), thisVal);
		}
		List<Var> params = calleeIR.getParams();
		List<Var> args = exp.getArgs();
		for (int i = 0; i < params.size(); i++) {
			Value av = valueOf(args.get(i), f.env);
			if (av == null && args.get(i).getType() instanceof IntType) {
				av = new IntValue(eval(args.get(i), f.env));
			}
			if (av != null)
				calleeEnv.put(params.get(i), av);
		}
		f.pc++;
		s.stack.push(new Frame(calleeIR, calleeEnv, invoke.getResult()));
		worklist.push(s);
	}

	private boolean allowed(State s, Frame f, Stmt from, Stmt to) {
		LoopInfo info = loopinfo(f.ir);
		if (info.backEdges.contains(new Edge(from, to)))
			return s.loopCnt.getOrDefault(to, 0) < LOOP_UNROLL;
		return true;
	}

	private void applyTransit(State s, Frame f, Stmt from, Stmt to) {
		LoopInfo info = loopinfo(f.ir);
		if (info.backEdges.contains(new Edge(from, to)))
			s.loopCnt.merge(to, 1, Integer::sum);
		else if (info.headers.contains(to) && !info.bodyOf.get(to).contains(from))
			s.loopCnt.put(to, 0);
	}

	private LoopInfo loopinfo(IR ir) {
		LoopInfo info = loopCache.get(ir);
		if (info == null) {
			info = computeLoopInfo(ir);
			loopCache.put(ir, info);
		}
		return info;
	}

	private LoopInfo computeLoopInfo(IR ir) {
		List<Stmt> stmts = ir.getStmts();
		Map<Stmt, List<Stmt>> succ = new IdentityHashMap<>();
		Map<Stmt, List<Stmt>> pred = new IdentityHashMap<>();
		for (int i = 0; i < stmts.size(); i++) {
			Stmt st = stmts.get(i);
			List<Stmt> ss = new ArrayList<>();
			if (st instanceof If iff) {
				ss.add(iff.getTarget());
				if (i + 1 < stmts.size())
					ss.add(stmts.get(i + 1));
			} else if (st instanceof Goto g) {
				ss.add(g.getTarget());
			} else if (!(st instanceof Return)) {
				if (i + 1 < stmts.size())
					ss.add(stmts.get(i + 1));
			}
			succ.put(st, ss);
			for (Stmt t : ss)
				pred.computeIfAbsent(t, k -> new ArrayList<>()).add(st);
		}

		LoopInfo info = new LoopInfo();
		if (stmts.isEmpty())
			return info;
		Set<Stmt> onStack = new HashSet<>();
		Set<Stmt> done = new HashSet<>();
		Deque<Stmt> dfsStack = new ArrayDeque<>();
		Deque<Integer> childIdx = new ArrayDeque<>();
		Stmt entry = stmts.get(0);
		dfsStack.push(entry);
		childIdx.push(0);
		onStack.add(entry);
		while (!dfsStack.isEmpty()) {
			Stmt u = dfsStack.peek();
			List<Stmt> ss = succ.getOrDefault(u, List.of());
			int i = childIdx.pop();
			if (i >= ss.size()) {
				onStack.remove(u);
				done.add(u);
				dfsStack.pop();
				continue;
			}
			childIdx.push(i + 1);
			Stmt v = ss.get(i);
			if (onStack.contains(v)) {
				info.backEdges.add(new Edge(u, v));
				info.headers.add(v);
			} else if (!done.contains(v)) {
				dfsStack.push(v);
				childIdx.push(0);
				onStack.add(v);
			}
		}
		for (Edge e : info.backEdges) {
			Stmt u = e.from(), v = e.to();
			Set<Stmt> body = info.bodyOf.computeIfAbsent(v, k -> new HashSet<>());
			body.add(v);
			Deque<Stmt> q = new ArrayDeque<>();
			q.add(u);
			while (!q.isEmpty()) {
				Stmt n = q.poll();
				if (n == v || !body.add(n))
					continue;
				for (Stmt p : pred.getOrDefault(n, List.of()))
					q.add(p);
			}
		}
		return info;
	}

	private IntegerFormula eval(Exp exp, Map<Var, Value> env) {
		if (exp instanceof IntLiteral lit)
			return imgr.makeNumber(lit.getValue());
		if (exp instanceof Var var)
			return ((IntValue) env.computeIfAbsent(var,
					k -> new IntValue(imgr.makeVariable(
							"uninit_" + alphas.size() + "_" + var.getName() + "_" + System.identityHashCode(var)))))
					.formula();

		// *********************************************************************************
		// TODO(W2): ref 类型 Var 不得进入此分支，到时按 lhv/rhv 类型分流*/

		if (exp instanceof NegExp neg)
			return imgr.negate(eval(neg.getOperand(), env));
		if (exp instanceof ArithmeticExp a) {
			IntegerFormula l = eval(a.getOperand1(), env), r = eval(a.getOperand2(), env);
			return switch (a.getOperator()) {
				case ADD -> imgr.add(l, r);
				case SUB -> imgr.subtract(l, r);
				case MUL -> imgr.multiply(l, r);
				default -> throw new UnsupportedOperationException(
						"unsupported arith op: " + a.getOperator() + " in " + a);
			};
		}
		throw new UnsupportedOperationException("unsupported exp: " + exp.getClass().getName());
	}

	private BooleanFormula evalCondition(ConditionExp c, Map<Var, Value> env) {
		IntegerFormula l = eval(c.getOperand1(), env), r = eval(c.getOperand2(), env);
		return switch (c.getOperator()) {
			case EQ -> imgr.equal(l, r);
			case NE -> bmgr.not(imgr.equal(l, r));
			case LT -> imgr.lessThan(l, r);
			case LE -> imgr.lessOrEquals(l, r);
			case GT -> imgr.greaterThan(l, r);
			case GE -> imgr.greaterOrEquals(l, r);
			default -> throw new UnsupportedOperationException(
					"unsupported cond op: " + c.getOperator() + " in " + c);
		};
	}

	private boolean feasible(List<BooleanFormula> pc) {
		try {
			prover.push();
			try {
				for (BooleanFormula c : pc)
					prover.addConstraint(c);
				return !prover.isUnsat();
			} finally {
				prover.pop();
			}
		} catch (Exception e) {
			throw new RuntimeException(e);
		}
	}

	private List<BigInteger> solve(List<BooleanFormula> pc) {
		try {
			prover.push();
			try {
				for (BooleanFormula c : pc)
					prover.addConstraint(c);
				if (prover.isUnsat())
					return null;
				try (Model model = prover.getModel()) {
					List<BigInteger> input = new ArrayList<>(alphas.size());
					for (IntegerFormula a : alphas)
						input.add(model.evaluate(a));
					return input;
				}
			} finally {
				prover.pop();
			}
		} catch (Exception e) {
			throw new RuntimeException(e);
		}
	}
}
