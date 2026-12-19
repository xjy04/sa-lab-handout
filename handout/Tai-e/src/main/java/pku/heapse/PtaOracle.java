package pku.heapse;

import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pku.InterPointerAnalysis;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

public class PtaOracle {
    private final InterPointerAnalysis pta;
    private final Map<Integer, Stmt> idToNew = new HashMap<>();

    public PtaOracle(InterPointerAnalysis pta) {
        this.pta = pta;
        pta.getNewIds().forEach((s, id) -> idToNew.put(id, s));
    }

    private Set<Obj> toObjs(Set<Integer> ids) {
        Set<Obj> out = new HashSet<>();
        for (int id : ids)
            if (idToNew.get(id) instanceof New n)
                out.add(new Obj(n, n.getRValue().getType(), 0));
        return out;
    }

    public Set<Obj> lookup(Var v) { return toObjs(pta.ptsOfVar(v)); }

    public Set<Obj> lookupRet(JMethod m) { return toObjs(pta.ptsOfRet(m)); }
}