package pku.heapse;
import pascal.taie.ir.stmt.New;
import pascal.taie.language.type.Type;
public record Obj(New allocSite, Type type, int serial) { }