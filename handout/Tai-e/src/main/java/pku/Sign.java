package pku;

public enum Sign {
    POS("+"), NEG("-"), ZERO("0"), NONNEG("+0"), NONPOS("-0"), TOP("+-0");

    public String text;

    Sign(String text) {
        this.text = text;
    }

    public static Sign vsign(int v) {
        return (v > 0) ? POS : ((v < 0) ? NEG : ZERO);
    }

    public Sign neg() {
        return switch (this) {
            case POS -> NEG;
            case NEG -> POS;
            case NONNEG -> NONPOS;
            case NONPOS -> NONNEG;
            default -> this;
        };
    }

    private boolean hasPos() {
        return this == POS || this == NONNEG || this == TOP;
    }

    private boolean hasNeg() {
        return this == NEG || this == NONPOS || this == TOP;
    }

    private boolean hasZero() {
        return this == ZERO || this == NONNEG || this == NONPOS || this == TOP;
    }

    private Sign[] expand() {
        return switch (this) {
            case POS -> new Sign[] { POS };
            case NEG -> new Sign[] { NEG };
            case ZERO -> new Sign[] { ZERO };
            case NONNEG -> new Sign[] { POS, ZERO };
            case NONPOS -> new Sign[] { NEG, ZERO };
            case TOP -> new Sign[] { POS, NEG, ZERO };
        };
    }

    private Sign combine(boolean p, boolean n, boolean z) {
        if (p && n)
            return TOP;
        if (p)
            return z ? NONNEG : POS;
        if (n)
            return z ? NONPOS : NEG;
        return z ? ZERO : TOP;
    }

    public Sign join(Sign o) {
        if (this == o)
            return this;
        boolean p = hasPos() || o.hasPos(), n = hasNeg() || o.hasNeg(), z = hasZero() || o.hasZero();
        return combine(p, n, z);
    }

    public Sign add(Sign o) {
        boolean p = false, n = false, z = false;
        for (Sign a : expand())
            for (Sign b : o.expand()) {
                if (a == b || b == ZERO) {
                    if (a == ZERO)
                        z = true;
                    else if (a == POS)
                        p = true;
                    else
                        n = true;
                } else if (a == ZERO) {
                    if (b == POS)
                        p = true;
                    else
                        n = true;
                } else
                    return TOP;
            }
        return combine(p, n, z);
    }

    public Sign sub(Sign o) {
        return add(o.neg());
    }

    public Sign mul(Sign o) {
        boolean p = false, n = false, z = false;
        for (Sign a : expand())
            for (Sign b : o.expand()) {
                if (a == ZERO || b == ZERO)
                    z = true;
                else if (a == b)
                    p = true;
                else
                    n = true;
            }
        return combine(p, n, z);
    }

    public Sign div(Sign o) {
        if (o.hasZero())
            return TOP;
        boolean p = false, n = false, z = true;
        for (Sign a : expand())
            for (Sign b : o.expand()) {
                if (a == ZERO)
                    continue;
                else if (a == b)
                    p = true;
                else
                    n = true;
            }
        return combine(p, n, z);
    }

    public Sign rem(Sign o) {
        if (o.hasZero())
            return TOP;
        if (this == TOP)
            return TOP;
        if (this == ZERO)
            return ZERO;
        return hasNeg() ? NONPOS : NONNEG;
    }
}
