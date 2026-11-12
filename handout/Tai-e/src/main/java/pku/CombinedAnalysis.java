package pku;

import java.util.*;
import pascal.taie.ir.stmt.Stmt;
public class CombinedAnalysis {

    public static CourseResult run() {
        var sign = new CombinedSignAnalysis();
        var pointer = new CombinedPointerAnalysis(sign.result());
        Map<Object, Set<Integer>> pts = Map.of();
        Map<Stmt, Integer> newIds = Map.of();
        int round = 0;
        while (true) {
            var sr = sign.solve(pts, newIds);
            pointer.solve(sr.reachable(), sr.indexsign());
            round++;
            Map<Object, Set<Integer>> prev = pts;
            pts = new HashMap<>(pointer.pointers);
            newIds = new HashMap<>(pointer.newIds);
            if (prev.equals(pts) || round >= 10) break;
        }
        return sign.result();
    }
}