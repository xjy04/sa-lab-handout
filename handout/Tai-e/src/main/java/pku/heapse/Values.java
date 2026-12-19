package pku.heapse;

import org.sosy_lab.java_smt.api.IntegerFormulaManager;

import java.util.HashSet;
import java.util.Set;

public final class Values {
    private Values() { }

    private static int JOIN_N = 0;

    public static Value join(Value a, Value b, IntegerFormulaManager imgr) {
        if (a instanceof RefValue ra && b instanceof RefValue rb) {
            Set<Obj> u = new HashSet<>(ra.objs());
            u.addAll(rb.objs());
            return new RefValue(Set.copyOf(u), ra.mayNull() || rb.mayNull(), ra.unknown() || rb.unknown());
        }
        // int ∨ int：没有合流条件可表达，给全新无约束符号（= ⊤，sound 近似）
        return new IntValue(imgr.makeVariable("join_" + (JOIN_N++)));
    }
}