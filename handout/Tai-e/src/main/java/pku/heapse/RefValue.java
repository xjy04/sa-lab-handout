package pku.heapse;

import java.util.Set;

public record RefValue(Set<Obj> objs, boolean mayNull, boolean unknown) implements Value {
	public RefValue(Set<Obj> objs, boolean mayNull) {
        this(objs, mayNull, false);
    }
	RefValue withoutNull() {
		return new RefValue(objs, false);
	}
}