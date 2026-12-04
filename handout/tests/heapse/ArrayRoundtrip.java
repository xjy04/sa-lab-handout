// tests/heapse/ArrayRoundtrip.java
package heapse;
import benchmark.internal.Benchmark;
public class ArrayRoundtrip {
    public static void ArrayRoundtrip(int x) {
        int[] a = new int[4];
        a[1] = x;
        if (a[1] > 0) Benchmark.reach(1); else Benchmark.reach(2);
    }
}