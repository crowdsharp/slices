import ReservoirSamplingDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace ReservoirSamplingDag.BinomialAbsorptionIdentityAdapter
open ReservoirSamplingDag.Specs
theorem binomial_absorption_ok : BinomialAbsorptionIdentityAdapterSpec := by
  intro t k hk hkt
  have ht : (((t + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero t)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hc : (Nat.choose t k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkt).ne'
  have hcs : (Nat.choose (t + 1) k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ t + 1)).ne'
  have habsorb : (Nat.choose t k : ℝ) * ((t + 1 : ℕ) : ℝ) =
      (Nat.choose (t + 1) k : ℝ) * ((t + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq t k
  have hsub : ((t + 1 - k : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) - (k : ℝ) :=
    Nat.cast_sub (by omega)
  have hcancel : ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) * (1 / (k : ℝ)) =
      1 / ((t + 1 : ℕ) : ℝ) := by field_simp
  constructor
  · rw [hsub] at habsorb
    field_simp
    nlinarith only [habsorb]
  · rw [hcancel]
    field_simp
    nlinarith only [habsorb]
#print axioms binomial_absorption_ok
end ReservoirSamplingDag.BinomialAbsorptionIdentityAdapter
