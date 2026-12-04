// tests/heapse/ArrayDefault.java
package heapse;
import benchmark.internal.Benchmark;
public class ArrayDefault {
    public static void ArrayDefault(int x) {
        int[] a = new int[3];
        if (a[2] == 0) Benchmark.reach(1); else Benchmark.reach(2);
    }
}