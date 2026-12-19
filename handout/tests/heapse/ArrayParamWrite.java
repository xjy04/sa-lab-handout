// tests/heapse/ArrayParamWrite.java —— 数组穿过调用边界的写回读
package heapse;
import benchmark.internal.Benchmark;
public class ArrayParamWrite {
    static void fill(int[] a, int i, int v) { a[i] = v; }
    public static void ArrayParamWrite() {
        int[] a = new int[3];
        fill(a, 1, 99);
        if (a[1] == 99) Benchmark.reach(1);
        if (a[0] == 99) Benchmark.reach(2);
    }
}
// 期望：1 可达，2 unreachable