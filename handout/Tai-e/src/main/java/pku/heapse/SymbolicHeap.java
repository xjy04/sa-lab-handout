package pku.heapse;

import org.sosy_lab.java_smt.api.ArrayFormula;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import pascal.taie.language.classes.JField;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.Type;

import java.util.HashMap;
import java.util.Map;

public class SymbolicHeap {

    public record FieldLoc(Obj base, JField field) { }

    private final IntegerFormulaManager imgr;
    private final Map<FieldLoc, Value> fields = new HashMap<>();
    private final Map<JField, Value> statics = new HashMap<>();
    private final Map<Obj, ArrayFormula<IntegerFormula, IntegerFormula>> arrays = new HashMap<>();
    private final Map<Obj, IntValue> arrayLen = new HashMap<>();

    public SymbolicHeap(IntegerFormulaManager imgr) {
        this.imgr = imgr;
    }

    // ---------- 字段（不变） ----------

    public Value readField(Obj o, JField jf) {
        return fields.getOrDefault(new FieldLoc(o, jf), defaultOf(jf.getType()));
    }

    public void writeField(Obj o, JField jf, Value v, boolean strong) {
        FieldLoc loc = new FieldLoc(o, jf);
        if (strong) fields.put(loc, v);
        else fields.merge(loc, v, (a, b) -> Values.join(a, b, imgr));
    }

    public Value readStatic(JField jf) {
        return statics.getOrDefault(jf, defaultOf(jf.getType()));
    }

    public void writeStatic(JField jf, Value v) {
        statics.put(jf, v);
    }

    // ---------- 数组（SMT ArrayFormula + 独立长度公式） ----------

    public void setArray(Obj arr, ArrayFormula<IntegerFormula, IntegerFormula> a) {
        arrays.put(arr, a);
    }

    public ArrayFormula<IntegerFormula, IntegerFormula> getArray(Obj arr) {
        return arrays.get(arr);
    }

    public void setArrayLen(Obj arr, IntValue len) {
        arrayLen.put(arr, len);
    }

    public IntValue getArrayLen(Obj arr) {
        return arrayLen.get(arr);
    }

    Value defaultOf(Type t) {
        if (t instanceof IntType) return new IntValue(imgr.makeNumber(0));
        return new RefValue(java.util.Set.of(), true, true);
    }

    public SymbolicHeap copy() {
        SymbolicHeap h = new SymbolicHeap(imgr);
        h.fields.putAll(fields);
        h.statics.putAll(statics);
        h.arrays.putAll(arrays);        // ArrayFormula 不可变（store 返回新公式），浅拷贝安全
        h.arrayLen.putAll(arrayLen);
        return h;
    }
}