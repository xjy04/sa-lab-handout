// tests/heapse/TwoObjects.java —— 两个分配点互不干扰
package heapse;
import benchmark.internal.Benchmark;
class Box { int v; }
public class TwoObjects {
    public static void TwoObjects(int x) {
        Box a = new Box();
        Box b = new Box();
        a.v = 1; b.v = 2;
        if (a.v == 1 && b.v == 2) Benchmark.reach(1);
        if (a.v == 2) Benchmark.reach(2);
    }
}
// 期望：1 可达，2 unreachable —— 考堆位置按对象区分