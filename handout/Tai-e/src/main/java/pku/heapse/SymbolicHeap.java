package pku.heapse;

import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import pascal.taie.language.classes.JField;      // ← 以你 A4 代码的 import 为准
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.Type;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.BiPredicate;

public class SymbolicHeap {

    public record FieldLoc(Obj base, JField field) { }
    public record AStore(IntValue index, Value value) { }

    private final IntegerFormulaManager imgr;
    private final Map<FieldLoc, Value> fields = new HashMap<>();
    private final Map<JField, Value> statics = new HashMap<>();
    private final Map<Obj, List<AStore>> arrayStores = new HashMap<>();
    private final Map<Obj, IntValue> arrayLen = new HashMap<>();

    public SymbolicHeap(IntegerFormulaManager imgr) {
        this.imgr = imgr;
    }

    // ---------- 字段 ----------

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
        statics.merge(jf, v, (a, b) -> Values.join(a, b, imgr));   // 静态域一律弱更新
    }

    // ---------- 数组（store list） ----------

    public void setArrayLen(Obj arr, IntValue len) {
        arrayLen.put(arr, len);
    }

    public void appendStore(Obj arr, AStore store) {
        arrayStores.computeIfAbsent(arr, k -> new ArrayList<>()).add(store);
    }

    public Value readArray(Obj arr, IntValue idx, Type elemType,
                           BiPredicate<IntValue, IntValue> mustEqual,
                           BiPredicate<IntValue, IntValue> mustDiffer) {
        Value acc = null;
        List<AStore> stores = arrayStores.getOrDefault(arr, List.of());
        for (int k = stores.size() - 1; k >= 0; k--) {          // 从新到旧
            AStore st = stores.get(k);
            if (mustDiffer.test(idx, st.index())) continue;
            if (mustEqual.test(idx, st.index()))
                return acc == null ? st.value() : Values.join(acc, st.value(), imgr);
            acc = acc == null ? st.value() : Values.join(acc, st.value(), imgr);
        }
        Value def = defaultOf(elemType);
        return acc == null ? def : Values.join(acc, def, imgr);
    }

    // ---------- 出厂默认值：int→0，引用→必为 null ----------

    private Value defaultOf(Type t) {
        if (t instanceof IntType) return new IntValue(imgr.makeNumber(0));
        return new RefValue(java.util.Set.of(), true);
    }

    // ---------- fork 时复制（store list 必须逐对象深拷贝 list） ----------

    public SymbolicHeap copy() {
        SymbolicHeap h = new SymbolicHeap(imgr);
        h.fields.putAll(fields);
        h.statics.putAll(statics);
        arrayStores.forEach((k, v) -> h.arrayStores.put(k, new ArrayList<>(v)));
        h.arrayLen.putAll(arrayLen);
        return h;
    }
}