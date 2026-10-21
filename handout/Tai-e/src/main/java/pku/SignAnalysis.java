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

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;

public class SignAnalysis {

    private final Map<Stmt, Map<Var, Sign>> inFacts = new HashMap<>();
    private final Map<Stmt, Map<Var, Sign>> outFacts = new HashMap<>();
    private final CourseResult result = new CourseResult();

    public CourseResult solve() {
        IR ir = World.get().getMainMethod().getIR();
        CFG<Stmt> cfg = new CFGBuilder(AnalysisConfig.of("cfg", "exception", null, "dump", false)).analyze(ir);
        Deque<Stmt> worklist = new ArrayDeque<>();
        for (Stmt s : cfg) {
            inFacts.put(s, new HashMap<>());
            outFacts.put(s, new HashMap<>());
            worklist.offer(s);
        }

        while (!worklist.isEmpty()) {
            Stmt s = worklist.poll();
            Map<Var, Sign> in = new HashMap<>();
            for (Stmt pre : cfg.getPredsOf(s)) {
                for (Map.Entry<Var, Sign> e : outFacts.get(pre).entrySet()) {
                    in.merge(e.getKey(), e.getValue(), Sign::join);
                }
            }
            inFacts.put(s, in);
            Map<Var, Sign> out = new HashMap<>(in);
            if (s instanceof AssignStmt<?, ?> assign && assign.getLValue() instanceof Var v) {
                out.put(v, eval(assign.getRValue(), in));
            }
            if (!out.equals(outFacts.get(s))) {
                outFacts.put(s, out);
                for (Stmt succ : cfg.getSuccsOf(s)) worklist.offer(succ);
            }
        }

        for (Stmt s : cfg) if (s instanceof Invoke call) {
            var ref = call.getInvokeExp().getMethodRef();
            if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                    && ref.getName().equals("testSign")) {
                int id = ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
                Var x = (Var) call.getInvokeExp().getArg(1);
                result.sign(id, inFacts.get(s).getOrDefault(x, Sign.TOP).text);
            }
        }
        return result;
    }

    private Sign eval(Object rv, Map<Var, Sign> in) {
        if (rv instanceof IntLiteral lit) return Sign.vsign(lit.getValue());
        if (rv instanceof Var var) return in.getOrDefault(var, Sign.TOP);
        if (rv instanceof NegExp neg)              // 一元负号：-x
            return in.getOrDefault(neg.getOperand(), Sign.TOP).neg();
        if (rv instanceof ArrayLengthExp) return Sign.NONNEG;   // args.length
        if (rv instanceof BinaryExp b && b.getOperator() instanceof ArithmeticExp.Op op) {
            Sign l = in.getOrDefault(b.getOperand1(), Sign.TOP);
            Sign r = in.getOrDefault(b.getOperand2(), Sign.TOP);
            return switch (op) {
                case ADD -> l.add(r);
                case SUB -> l.sub(r);
                case MUL -> l.mul(r);
                case DIV -> l.div(r);
                case REM -> l.rem(r);
            };
        }
        return Sign.TOP;   // 其余形式一律过近似
    }
}