// tests/heapse/LoopAlloc.java —— 循环内分配，上一轮对象的字段必须独立
package heapse;
import benchmark.internal.Benchmark;
public class LoopAlloc {
    static class Box { int x; }
    public static void LoopAlloc() {
        Box last = null;
        for (int i = 0; i < 3; i++) {
            Box b = new Box();
            b.x = i;
            if (last != null && last.x == i - 1) Benchmark.reach(1);
            last = b;
        }
    }
}
// 期望：1 可达；serial-0 旧代码下 last 与 b 撞身份会误判 unreachable