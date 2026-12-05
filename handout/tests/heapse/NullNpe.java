package heapse;
import benchmark.internal.Benchmark;
public class NullNpe {
    static class Box { int v; }

    public static int NullNpe(int x) {
        Box b = null;
        if (x > 5) {
            Benchmark.reach(1);
        }
        int r = b.v;  
        Benchmark.reach(2); 
        return r;
    }
}