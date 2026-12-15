package heapse;

import benchmark.internal.Benchmark;

public class DeepChainNpe {
    static class Box {
        int v;
    }

    static Box make1(int x) {
        if (x > 10000) {
            Box b = new Box();
            b.v = 1;
            return b;
        }
        return null;
    }

    static Box make2(int x) { return make1(x); }
    static Box make3(int x) { return make2(x); }
    static Box make4(int x) { return make3(x); }
    static Box make5(int x) { return make4(x); }
    static Box make6(int x) { return make5(x); }

    public static void DeepChainNpe(int x) {
        Box b = make6(x);   // 6 层静态调用，超过 CALL_DEPTH 被截断
        int r = b.v;        // b 未知：无 PTA 时误报 must-NPE，有 PTA 时应恢复
        if (r == 0) {
            Benchmark.reach(1);
        }
        if (r == 1) {
            Benchmark.reach(2);
        }
    }
}