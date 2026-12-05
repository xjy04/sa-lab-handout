package heapse;

import benchmark.internal.Benchmark;

public class MaybeNpe {
    static class Box { int v; }

    public static int MaybeNpe(int x) {
        Box b;
        if (x > 0) {
            b = new Box();
            b.v = 7;
        } else {
            b = null;
        }
        int r = b.v;              // x≤0 路径：must-NPE，报告后截断
        if (r == 7) {
            Benchmark.reach(1);   // 可达（x>0 路径）
        }
        if (r == 8) {
            Benchmark.reach(2);   // 永不可达：防提早退出的"保险丝"
        }
        return r;
    }
}