package pku.heapse;

import java.util.Set;

public record RefValue(Set<Obj> objs, boolean mayNull) implements Value {
	RefValue withoutNull() {
		return new RefValue(objs, false);
	}
}