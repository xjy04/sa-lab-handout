package heapse;

import benchmark.internal.Benchmark;

public class RefEqTrue {
    static class Box { }

    public static int RefEqTrue(int x) {
        Box a = new Box();
        Box b = a;                  // 别名：同一 alloc site
        if (a == b) {
            Benchmark.reach(1);     // 必达
        } else {
            Benchmark.reach(2);     // 不可达
        }
        return 0;
    }
}