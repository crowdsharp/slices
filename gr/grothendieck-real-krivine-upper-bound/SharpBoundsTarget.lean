import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Real Grothendieck Constant Upper Bound K_G^ℝ (Krivine π / (2 ln(1 + √2)) ≈ 1.78221) (`grothendieck-real-krivine-upper-bound`):
    Certified upper bound on the real Grothendieck constant K_G^ℝ. -/
def target_prop (C : ℝ) : Prop :=
  Real.pi / (2 * Real.log (1 + Real.sqrt 2)) ≤ C

end SharpBounds

namespace SharpBounds
private theorem logLower : (8813735870195430 / 10000000000000000 : ℝ) ≤ Real.log (1 + Real.sqrt 2) := by
  let t : ℝ := 414213562373095048 / 1000000000000000000
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t < 1 := by norm_num [t]
  have hroot : (1414213562373095048 / 1000000000000000000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hratio : (1 + t) / (1 - t) ≤ 1 + Real.sqrt 2 := by
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    dsimp [t]
    linarith only [hroot]
  have hmono := Real.log_le_log (div_pos (by positivity) (sub_pos.mpr ht1)) hratio
  have h := Real.sum_range_le_log_div ht0 ht1 20
  norm_num [t, Finset.sum_range_succ] at h
  dsimp [t] at hmono
  linarith only [h,hmono]

theorem target_bound : target_prop (1782213978191370 / 1000000000000000) := by
  have hp : 0 < 2 * Real.log (1 + Real.sqrt 2) := by linarith only [logLower]
  unfold target_prop
  apply (div_le_iff₀ hp).mpr
  linarith only [Real.pi_lt_d20, logLower]
end SharpBounds

#print axioms SharpBounds.target_bound
