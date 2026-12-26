/-
Copyright 2026 Chris Hunt. Licensed under the Apache License, Version 2.0.
-/
module

public import Solution
public import Erdos699Track1

/-!
Prints the axioms used by the compared theorem (`Erdos699.erdos_699.variants.of_pow_29_le`)
and the main supporting theorems in `Erdos699Track1`.
Expected output for each: only a subset of `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Erdos699.erdos_699.variants.of_pow_29_le
#print axioms Erdos699Track1.L1_outside_4_6_8_9
#print axioms Erdos699Track1.L1_outside_4_6_8
#print axioms Erdos699Track1.counterexample_lt_sq
#print axioms Erdos699Track1.L4_case_i4
#print axioms Erdos699Track1.L5_case_i6
#print axioms Erdos699Track1.L5_case_i8
#print axioms Erdos699Track1.counterexample_pow_15_lt
#print axioms Erdos699Track1.erdos_699_of_pow_29_lt
