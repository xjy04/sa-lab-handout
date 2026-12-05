package heapse;

import benchmark.internal.Benchmark;

public class RefEqNull {
    static class Box { }

    public static int RefEqNull(int x) {
        Box a = new Box();
		if(x > 5) a = null;
        if (a == null) {
            Benchmark.reach(1);
        } else {
            Benchmark.reach(2);
        }
        return 0;
    }
}