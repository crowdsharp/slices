import Pass52CutoffCoefficient
import TwinBrunSieve.FareyPareto
import Mathlib.Tactic

namespace TwinBrunSieve.Certificate52
open scoped BigOperators

theorem fiveRoughSieve_nonneg_real (q : ℕ) : 0 ≤ (fiveRoughSieve q : ℝ) := by
  apply Rat.cast_nonneg.mpr
  rw [fiveRoughSieve_apply]
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := by
      intro he
      subst p
      exact ((coprime_six_iff q).mp h.2).1 hmem.2.1
    have h3 : 3 ≤ p := by have := hmem.1.two_le; omega
    apply div_nonneg (by norm_num)
    have : (3:ℚ) ≤ p := by exact_mod_cast h3
    linarith
  · norm_num

end TwinBrunSieve.Certificate52
