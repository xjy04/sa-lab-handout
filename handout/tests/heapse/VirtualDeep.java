package heapse;

import benchmark.internal.Benchmark;

interface Shape {
    int area();
}

class Circle implements Shape {
    public int area() {
        Benchmark.reach(1);
        return 1;
    }
}

class Square implements Shape {
    public int area() {
        Benchmark.reach(2);
        return 2;
    }
}

public class VirtualDeep {
    static Shape make1(int x) { return new Circle(); }   // 返回链上只有 Circle
    static Shape make2(int x) { return make1(x); }
    static Shape make3(int x) { return make2(x); }
    static Shape make4(int x) { return make3(x); }
    static Shape make5(int x) { return make4(x); }
    static Shape make6(int x) { return make5(x); }

    static Shape unused() { return new Square(); }        // Square 进 World，但流不到 make 链

    public static void VirtualDeep(int x) {
        Shape s = make6(x);
        int r = s.area();
        if (r == 1) {
            Benchmark.reach(3);
        }
    }
}