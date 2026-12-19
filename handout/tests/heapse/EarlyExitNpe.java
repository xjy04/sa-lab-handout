// tests/heapse/EarlyExitNpe.java —— 提早退出 vs 完全探索 的判别性测试
package heapse;
import benchmark.internal.Benchmark;
public class EarlyExitNpe {
    static class Box { int v; }
    public static void EarlyExitNpe(int x) {
        if (x > 0) {
            Benchmark.reach(1);
            return;
        }
        Box b = null;
        int r = b.v;                  // must-NPE：fallthrough，被推迟
    }
}