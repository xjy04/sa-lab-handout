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

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

public class PointerAnalysis {

    private record IField(int h, JField f) {}
    private record AElem(int h) {}
    private final CourseResult result;

    private final Map<Object, Set<Integer>> pointers = new HashMap<>();
    private final Map<Stmt, Integer> newIds = new HashMap<>();
    private final List<Invoke> queries = new ArrayList<>();

    public PointerAnalysis(CourseResult result) {
        this.result = result;
    }

    private Set<Integer> of(Object key) {
        return pointers.computeIfAbsent(key, k -> new TreeSet<>());
    }

    private static int idOf(Invoke call) {
        return ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
    }

    public void solve() {
        IR ir = World.get().getMainMethod().getIR();
        List<Stmt> stmts = ir.getStmts();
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
                        case "test" -> queries.add(call);
                    }
                }
            }
        }
        boolean changed = true;
        while (changed) {
            changed = false;
            for (Stmt s : stmts) changed |= apply(s);
        }
        for (Invoke call : queries) {
            Var x = (Var) call.getInvokeExp().getArg(1);
            result.pointsTo(idOf(call), new TreeSet<>(pointers.getOrDefault(x, Set.of())));
        }
    }

    private boolean apply(Stmt s) {
        boolean changed = false;
        if (s instanceof New n && newIds.containsKey(s)) {
            changed |= of(n.getLValue()).add(newIds.get(s));
        }
        else if (s instanceof Copy copy) {
            changed |= of(copy.getLValue()).addAll(of(copy.getRValue()));
        }
        else if (s instanceof StoreField sf) {
            Var y = (Var)sf.getRValue();
            if (sf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                JField f = ifa.getFieldRef().resolve();
                for (int h : new ArrayList<>(of(ifa.getBase())))
                    changed |= of(new IField(h, f)).addAll(of(y));
            } else if (sf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                changed |= of(sfa.getFieldRef().resolve()).addAll(of(y));
            }
        }
        else if (s instanceof LoadField lf) {
            Var x = (Var)lf.getLValue();
            if (lf.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                Var y = ifa.getBase();
                JField f = ifa.getFieldRef().resolve();
                for (int h : new ArrayList<>(of(y)))
                    changed |= of(x).addAll(of(new IField(h, f)));
            }
            else if (lf.getFieldAccess() instanceof StaticFieldAccess sfa) {
                changed |= of(x).addAll(of(sfa.getFieldRef().resolve()));
            }

        } else if (s instanceof StoreArray sa) {
            Var a = sa.getArrayAccess().getBase();
            Var y = (Var) sa.getRValue();
            for (int h : new ArrayList<>(of(a)))
                changed |= of(new AElem(h)).addAll(of(y));

        } else if (s instanceof LoadArray la) {
            Var a = la.getArrayAccess().getBase();
            Var x = (Var) la.getLValue();
            for (int h : new ArrayList<>(of(a)))
                changed |= of(x).addAll(of(new AElem(h)));
        }
        return changed;
    }
}