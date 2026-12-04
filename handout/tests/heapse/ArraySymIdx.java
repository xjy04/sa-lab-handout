// tests/heapse/ArraySymIdx.java
package heapse;
import benchmark.internal.Benchmark;
public class ArraySymIdx {
    public static void ArraySymIdx(int i) {
        if (i >= 0 && i < 2) {
            int[] a = new int[2];
            a[i] = 7;
            if (a[i] == 7) Benchmark.reach(1); else Benchmark.reach(2);
        }
    }
}