import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Real Grothendieck Constant Upper Bound K_G^ℝ (Krivine π / (2 ln(1 + √2)) ≈ 1.78221) (`grothendieck-real-krivine-upper-bound`):
    Certified upper bound on the real Grothendieck constant K_G^ℝ. -/
def target_prop (C : ℝ) : Prop :=
  Real.pi / (2 * Real.log (1 + Real.sqrt 2)) ≤ C

set_option maxHeartbeats 1600000 in
private theorem logLower :
    (0.881373587019543025232609 : ℝ) ≤ Real.log (1 + Real.sqrt 2) := by
  let t : ℝ := 0.414213562373095048801688724209
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t < 1 := by norm_num [t]
  have hs : (1.414213562373095048801688724209 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hr : (1 + t) / (1 - t) ≤ 1 + Real.sqrt 2 := by
    apply (div_le_iff₀ (sub_pos.mpr ht1)).2
    dsimp [t]
    linarith only [hs]
  have hmono := Real.log_le_log (div_pos (by positivity) (sub_pos.mpr ht1)) hr
  have h := Real.sum_range_le_log_div ht0 ht1 36
  norm_num [t, Finset.sum_range_succ] at h
  dsimp [t] at hmono
  linarith only [h, hmono]

set_option maxHeartbeats 1600000 in
private theorem logUpper :
    Real.log (1 + Real.sqrt 2) ≤ (0.881373587019543025232610 : ℝ) := by
  let t : ℝ := 0.414213562373095048801688724210
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t < 1 := by norm_num [t]
  have hs : Real.sqrt 2 ≤ (1.414213562373095048801688724210 : ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hr : 1 + Real.sqrt 2 ≤ (1 + t) / (1 - t) := by
    apply (le_div_iff₀ (sub_pos.mpr ht1)).2
    dsimp [t]
    linarith only [hs]
  have hmono := Real.log_le_log (by positivity : (0 : ℝ) < 1 + Real.sqrt 2) hr
  have h := Real.log_div_le_sum_range_add ht0 ht1 36
  norm_num [t, Finset.sum_range_succ] at h
  dsimp [t] at hmono
  linarith only [h, hmono]

theorem target_bound : target_prop (178221397819136911178/100000000000000000000) := by
  have hp : 0 < 2 * Real.log (1 + Real.sqrt 2) := by linarith only [logLower]
  unfold target_prop
  apply (div_le_iff₀ hp).2
  linarith only [Real.pi_lt_d20, logLower]

theorem witness_bound : ¬ target_prop (178221397819136911177/100000000000000000000) := by
  have hp : 0 < 2 * Real.log (1 + Real.sqrt 2) := by linarith only [logLower]
  have h : (178221397819136911177/100000000000000000000 : ℝ) <
      Real.pi / (2 * Real.log (1 + Real.sqrt 2)) := by
    apply (lt_div_iff₀ hp).2
    linarith only [Real.pi_gt_d20, logUpper]
  exact not_le_of_gt h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.witness_bound
