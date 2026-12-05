package heapse;

import benchmark.internal.Benchmark;

public class JoinNpe {
    static class Box { int v; }
    static Box g;

    public static int JoinNpe(int x) {
        g = new Box();
        g.v = 3;
        if (x > 0) {
            g = null;             // 静态字段写（weak join 则 g = {B1} ∪ null）
        }
        Box p = g;
        int r = p.v;              // x>0 路径在此解引用
        if (r == 3 && x > 0) {
            Benchmark.reach(1);   // 只有 x>0 路径能到 → 强制探索 NPE 路径
        }
        Benchmark.reach(2);
        return r;
    }
}