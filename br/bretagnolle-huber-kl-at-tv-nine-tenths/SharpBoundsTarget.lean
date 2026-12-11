import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bretagnolle–Huber KL Divergence Floor at TV = 9/10 (ln(100/19) ≈ 1.66073 > Pinsker 1.62) (`bretagnolle-huber-kl-at-tv-nine-tenths`):
    Certified Bretagnolle–Huber logarithmic KL floor −ln(1 − (9/10)²) = ln(100/19) strictly exceeding Pinsker's bound. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ Real.log (100 / 19)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (166073119 / 100000000) := by
  have h := Real.sum_range_le_log_div (x := (81 : ℝ) / 119) (by norm_num) (by norm_num) 20
  have hratio : (1 + (81 : ℝ) / 119) / (1 - (81 : ℝ) / 119) = 100 / 19 := by norm_num
  rw [hratio] at h
  norm_num [Finset.sum_range_succ] at h
  unfold target_prop
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
