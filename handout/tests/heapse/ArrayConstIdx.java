// tests/heapse/ArrayConstIdx.java
package heapse;
import benchmark.internal.Benchmark;
public class ArrayConstIdx {
    public static void ArrayConstIdx(int x) {
        int[] a = new int[3];
        a[0] = 1; a[1] = 2;
        if (a[0] == 1 && a[1] == 2) Benchmark.reach(1);
        if (a[0] == 2) Benchmark.reach(2);
    }
}