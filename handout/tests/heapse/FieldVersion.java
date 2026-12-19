// tests/heapse/FieldVersion.java —— 同 allocSite 多实例的字段身份
package heapse;
import benchmark.internal.Benchmark;
public class FieldVersion {
    static class Box { int x; }
    static Box make(int v) { Box b = new Box(); b.x = v; return b; }
    public static void FieldVersion() {
        Box a = make(1);
        Box b = make(2);
        if (a.x == 1) Benchmark.reach(1);
        if (a.x == 2) Benchmark.reach(2);
    }
}
