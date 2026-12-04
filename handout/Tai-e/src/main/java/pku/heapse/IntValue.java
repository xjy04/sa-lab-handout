package pku.heapse;

import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;

public record IntValue(IntegerFormula formula) implements Value {
}