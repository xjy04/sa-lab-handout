// tests/heapse/StrongUpdate.java —— 单例强更新
package heapse;
import benchmark.internal.Benchmark;
class Box { int v; }
public class StrongUpdate {
    public static void StrongUpdate(int x) {
        Box a = new Box();
        a.v = 1;
        a.v = 2;
        if (a.v == 2) Benchmark.reach(1);
        if (a.v == 1) Benchmark.reach(2);
    }
}
// 期望：1 可达，2 unreachable —— 强更新生效；若弱更新 join，2 会被误判可达