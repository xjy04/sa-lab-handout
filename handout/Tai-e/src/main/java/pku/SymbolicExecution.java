package pku;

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

public class SymbolicExecution extends ProgramAnalysis<Void> {
    public static final String ID = "pku-se";

    private static final int LOOP_UNROLL = 64;
    private static final int CALL_DEPTH = 4;
    private static final long INPUT_MIN = -10000;
    private static final long INPUT_MAX = 10000;

    public SymbolicExecution(AnalysisConfig config) { super(config); }

    // ---------- 求解器 ----------
    private IntegerFormulaManager imgr;
    private BooleanFormulaManager bmgr;
    private ProverEnvironment prover;

    // ---------- 入口符号 ----------
    private final List<IntegerFormula> alphas = new ArrayList<>();

    // ---------- 结果----------
    private final Map<Integer, List<BigInteger>> solutions = new HashMap<>();
    private final Set<Integer> allIds = new TreeSet<>();

    // ---------- 循环结构缓存 ----------
    private final Map<IR, LoopInfo> loopCache = new IdentityHashMap<>();

    private record Edge(Stmt from, Stmt to) {}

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
        Map<Var, IntegerFormula> env; 
        final Var retVar;

        private Frame(IR ir, List<Stmt> stmts, Map<Stmt, Integer> index,
                      Map<Var, IntegerFormula> env, Var retVar) {
            this.ir = ir; this.stmts = stmts; this.index = index;
            this.env = env; this.retVar = retVar;
        }

        Frame(IR ir, Map<Var, IntegerFormula> env, Var retVar) {
            this(ir, ir.getStmts(), new IdentityHashMap<>(), env, retVar);
            for (int i = 0; i < stmts.size(); i++) index.put(stmts.get(i), i);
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

        State copy() {
            State t = new State();
            for (Frame fr : this.stack) t.stack.addLast(fr.copy());
            t.pc = new ArrayList<>(this.pc);
            t.loopCnt = new HashMap<>(this.loopCnt);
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
        if (entryClass == null) throw new IllegalStateException("entry class not found: " + className);
        JMethod entry = findEntryMethod(entryClass);

        try (SolverContext context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
            var fm = context.getFormulaManager();
            imgr = fm.getIntegerFormulaManager();
            bmgr = fm.getBooleanFormulaManager();
            try (ProverEnvironment pe = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
                prover = pe;
                explore(entry);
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
    }

    private void collectReachIds() {
        World.get().getClassHierarchy().applicationClasses().forEach(c -> {
            if (!c.getName().startsWith("benchmark.")) c.getDeclaredMethods().forEach(m -> {
                if (!m.isAbstract() && !m.isNative()) for (var stmt : m.getIR()) {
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
            if (m.isStatic() && m.getName().equals(simple)) return m;
        throw new IllegalStateException("entry method " + simple + " not found in " + n);
    }


    private void explore(JMethod entry) {
        IR entryIR = entry.getIR();
        Map<Var, IntegerFormula> env0 = new HashMap<>();
        State init = new State();
        List<Var> params = entryIR.getParams();
        for (int i = 0; i < params.size(); i++) {
            IntegerFormula a = imgr.makeVariable("alpha_" + i);
            alphas.add(a);
            env0.put(params.get(i), a);
            init.pc.add(imgr.greaterOrEquals(a, imgr.makeNumber(INPUT_MIN)));
            init.pc.add(imgr.lessOrEquals(a, imgr.makeNumber(INPUT_MAX)));
        }
        init.stack.push(new Frame(entryIR, env0, null));

        Deque<State> worklist = new ArrayDeque<>();
        worklist.push(init);
        while (!worklist.isEmpty()) {
            if (solutions.keySet().containsAll(allIds)) return;
            step(worklist.pop(), worklist);
        }
    }

    private void step(State s, Deque<State> worklist) {
        Frame f = s.stack.peek();
        Stmt stmt = f.stmts.get(f.pc);

        if (stmt instanceof If iff) {
            BooleanFormula cond = evalCondition(iff.getCondition(), f.env);
            State t = s.copy();
            branchTo(t, t.stack.peek(), stmt, iff.getTarget(), cond, worklist);
            if (f.pc + 1 < f.stmts.size()) branchTo(s, f, stmt, f.stmts.get(f.pc + 1), bmgr.not(cond), worklist);
            return;
        }
        if (stmt instanceof Goto g) {
			if(!allowed(s, f, stmt, g.getTarget())) return ;
            applyTransit(s, f, stmt, g.getTarget());
            f.pc = f.index.get(g.getTarget());
            worklist.push(s);
            return;
        }
        if (stmt instanceof Return ret) {
            Frame done = s.stack.pop();
            if (s.stack.isEmpty()) return;
            if (ret.getValue() != null && done.retVar != null) s.stack.peek().env.put(done.retVar, eval(ret.getValue(), done.env));
            worklist.push(s);
            return;
        }
        if (stmt instanceof Invoke invoke) {
            handleInvoke(s, f, stmt, invoke, worklist);
            return;
        }
        if (stmt instanceof DefinitionStmt<?, ?> def) {
            if (def.getLValue() instanceof Var lhs) f.env.put(lhs, eval(def.getRValue(), f.env));
            
        }
		fallThrough(s, f, stmt, worklist);
    }

    private void fallThrough(State s, Frame f, Stmt cur, Deque<State> worklist) {
        if (f.pc + 1 >= f.stmts.size()) {
            s.stack.pop();
            if (!s.stack.isEmpty()) worklist.push(s);
            return;
        }
        Stmt next = f.stmts.get(f.pc + 1);
        if (!allowed(s, f, cur, next)) return;
        applyTransit(s, f, cur, next);
        f.pc++;
        worklist.push(s);
    }

    private void branchTo(State s, Frame f, Stmt from, Stmt to, BooleanFormula cond, Deque<State> worklist) {
        if (!allowed(s, f, from, to)) return;
        applyTransit(s, f, from, to);
        f.pc = f.index.get(to);
        s.pc.add(cond);
        if (feasible(s.pc)) worklist.push(s);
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
                    if (sol != null) solutions.put(id, sol);
                }
            }
            fallThrough(s, f, stmt, worklist);
            return;
        }

        if (s.stack.size() - 1 >= CALL_DEPTH) return;
        JMethod callee = exp.getMethodRef().resolve();
        if (callee == null || callee.isAbstract() || callee.isNative() || !callee.getDeclaringClass().isApplication()) {
            fallThrough(s, f, stmt, worklist);
            return;
        }

        IR calleeIR = callee.getIR();
        Map<Var, IntegerFormula> calleeEnv = new HashMap<>();
        List<Var> params = calleeIR.getParams();
        List<Var> args = exp.getArgs();
        for (int i = 0; i < params.size(); i++) calleeEnv.put(params.get(i), eval(args.get(i), f.env));
        f.pc++; 
        s.stack.push(new Frame(calleeIR, calleeEnv, invoke.getResult()));
        worklist.push(s);
    }

    private boolean allowed(State s, Frame f, Stmt from, Stmt to) {
        LoopInfo info = loopinfo(f.ir);
        if (info.backEdges.contains(new Edge(from, to))) return s.loopCnt.getOrDefault(to, 0) < LOOP_UNROLL;
        return true;
    }

    private void applyTransit(State s, Frame f, Stmt from, Stmt to) {
        LoopInfo info = loopinfo(f.ir);
        if (info.backEdges.contains(new Edge(from, to))) s.loopCnt.merge(to, 1, Integer::sum);
        else if (info.headers.contains(to) && !info.bodyOf.get(to).contains(from)) s.loopCnt.put(to, 0);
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
                if (i + 1 < stmts.size()) ss.add(stmts.get(i + 1));
            } else if (st instanceof Goto g) {
                ss.add(g.getTarget());
            } else if (!(st instanceof Return)) {
                if (i + 1 < stmts.size()) ss.add(stmts.get(i + 1));
            }
            succ.put(st, ss);
            for (Stmt t : ss) pred.computeIfAbsent(t, k -> new ArrayList<>()).add(st);
        }

        LoopInfo info = new LoopInfo();
        if (stmts.isEmpty()) return info;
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
                if (n == v || !body.add(n)) continue;
                for (Stmt p : pred.getOrDefault(n, List.of())) q.add(p);
            }
        }
        return info;
    }

    private IntegerFormula eval(Exp exp, Map<Var, IntegerFormula> env) {
		if(exp instanceof IntLiteral lit) return imgr.makeNumber(lit.getValue());
		if(exp instanceof Var var) return env.computeIfAbsent(var, k -> imgr.makeVariable("uninit_" + alphas.size() + "_" + var.getName() + "_" + System.identityHashCode(var)));
        if(exp instanceof NegExp neg) return imgr.negate(eval(neg.getOperand(), env));
		if(exp instanceof ArithmeticExp a) {
			IntegerFormula l = eval(a.getOperand1(), env), r = eval(a.getOperand2(), env);
			return switch (a.getOperator()) {
				case ADD -> imgr.add(l, r);
				case SUB -> imgr.subtract(l ,r);
				case MUL -> imgr.multiply(l, r);
				default -> throw new UnsupportedOperationException(
                        "unsupported arith op: " + a.getOperator() + " in " + a);
			};
		}
        throw new UnsupportedOperationException("unsupported exp: " + exp.getClass().getName());
    }

    private BooleanFormula evalCondition(ConditionExp c, Map<Var, IntegerFormula> env) {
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
                for (BooleanFormula c : pc) prover.addConstraint(c);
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
                for (BooleanFormula c : pc) prover.addConstraint(c);
                if (prover.isUnsat()) return null;
                try (Model model = prover.getModel()) {
                    List<BigInteger> input = new ArrayList<>(alphas.size());
                    for (IntegerFormula a : alphas) input.add(model.evaluate(a));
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
