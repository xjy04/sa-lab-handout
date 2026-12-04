// tests/heapse/FieldRoundtrip.java —— 字段写入后读回
package heapse;
import benchmark.internal.Benchmark;
class Box { int v; }
public class FieldRoundtrip {
    public static void FieldRoundtrip(int x) {
        Box b = new Box();
        b.v = x;
        if (b.v > 0) Benchmark.reach(1); else Benchmark.reach(2);
    }
}
// 期望：1: <某个正数>，2: <某个非正数>（两个都可达）