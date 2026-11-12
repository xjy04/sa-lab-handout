package pku;
import pascal.taie.ir.stmt.Invoke;
import java.util.ArrayList;
import java.util.List;

public record Ctx(List<Invoke> sites) {
    public Ctx insert(Invoke site) {
        var copy = new ArrayList<>(sites);
        copy.add(site);
        if (copy.size() > 3) copy.remove(0);
        return new Ctx(List.copyOf(copy));
    }
}