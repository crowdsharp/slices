import LandauN2Plus1Dag.Specs
import Mathlib.NumberTheory.LegendreSymbol.Basic

open scoped Classical

namespace LandauN2Plus1Dag.OddPrimeDivisorOneModFourWitness


theorem odd_divisor_1mod4_ok : LandauN2Plus1Dag.Specs.OddPrimeDivisorOneModFourWitnessSpec := by

  intro n p hp hp3 hd
  let _prime : Fact p.Prime := ⟨hp⟩
  have hzero : ((n^2+1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hsum : (n : ZMod p)^2 + 1 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using hzero
  have hsq : (n : ZMod p)^2 = -1 := eq_neg_of_add_eq_zero_left hsum
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp
    (show IsSquare (-1 : ZMod p) from ⟨(n : ZMod p), by simpa only [pow_two] using hsq.symm⟩)
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega


end LandauN2Plus1Dag.OddPrimeDivisorOneModFourWitness
