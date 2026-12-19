// tests/heapse/CalleeWrite.java —— callee 通过参数写堆，caller 读回
package heapse;
import benchmark.internal.Benchmark;
public class CalleeWrite {
    static class Box { int x; }
    static void setX(Box b, int v) { b.x = v; }
    public static void CalleeWrite() {
        Box a = new Box();
        setX(a, 7);
        if (a.x == 7) Benchmark.reach(1);
        if (a.x == 8) Benchmark.reach(2);
    }
}
// 期望：1 可达，2 unreachable