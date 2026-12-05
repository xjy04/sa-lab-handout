// tests/heapse/VirtualCall.java —— 单目标精确分派
package heapse;
import benchmark.internal.Benchmark;
interface Shape { int area(); }
class Circle implements Shape { public int area() { return 1; } }
class Square implements Shape { public int area() { return 2; } }
public class VirtualCall {
    public static void VirtualCall(int x) {
        Shape s = new Circle();
        if (s.area() == 1) Benchmark.reach(1); else Benchmark.reach(2);
    }
}
// 预期：1 可达，2 unreachable —— 若按声明类型 Shape 走 CHA，Circle/Square 两个目标都会试，
// area()=2 的 Square 分支会让 2 误判可达；精确分派只有 Circle，2 必须 unreachable