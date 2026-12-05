package heapse;

import benchmark.internal.Benchmark;

public class RefEqFalse {
    static class Box { }

    public static int RefEqFalse(int x) {
        Box a = new Box();
        Box b = new Box();          // 不同 alloc site
        if (a == b) {
            Benchmark.reach(1);     // 不可达
        } else {
            Benchmark.reach(2);     // 必达
        }
        return 0;
    }
}