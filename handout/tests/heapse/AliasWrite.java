// tests/heapse/AliasWrite.java —— 别名：通过 b 写，通过 a 读到
package heapse;
import benchmark.internal.Benchmark;
class Box { int v; }
public class AliasWrite {
    public static void AliasWrite(int x) {
        Box a = new Box();
        Box b = a;
        b.v = 5;
        if (a.v == 5) Benchmark.reach(1); else Benchmark.reach(2);
    }
}
// 期望：1 可达，2 unreachable —— 考 Copy 的引用传递