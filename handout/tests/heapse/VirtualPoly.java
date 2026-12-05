// tests/heapse/VirtualPoly.java —— 路径敏感多态
package heapse;
import benchmark.internal.Benchmark;
interface Shape { int area(); }
class Circle implements Shape { public int area() { return 1; } }
class Square implements Shape { public int area() { return 2; } }
public class VirtualPoly {
    public static void VirtualPoly(int x) {
        Shape s;
        if (x > 0) s = new Circle(); else s = new Square();
        int a = s.area();
        if (a == 1) Benchmark.reach(1);
        if (a == 2) Benchmark.reach(2);
        if (a == 3) Benchmark.reach(3);
    }
}
// 预期：1 可达（x>0 输入），2 可达（x<=0 输入），3 unreachable
// 这是"路径敏感分派"的直接证据：x>0 路径上 recv 只有 Circle