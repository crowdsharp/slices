import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Shor–Preskill BB84 security threshold lower bound `11 / 100 = 0.11 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C < (1 : ℝ) / 2 ∧
  ∀ p ∈ Set.Ioo (0 : ℝ) C,
    -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) ≤ (1 : ℝ) / 2

end SharpBounds

namespace SharpBounds

private theorem logTwoLower : (693147180559945309417/1000000000000000000000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 23
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = (2:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem logFirstRatioUpper : Real.log (2500000000000000/2200557288767191 : ℝ) ≤ 63790045256114547111/500000000000000000000 := by
  have h := Real.log_div_le_sum_range_add (x := (299442711232809/4700557288767191 : ℝ)) (by norm_num) (by norm_num) 9
  rw [show (1+(299442711232809/4700557288767191:ℝ))/(1-(299442711232809/4700557288767191:ℝ)) = (2500000000000000/2200557288767191:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem logSecondRatioUpper : Real.log (20000000000000000/17799442711232809 : ℝ) ≤ 58282562551887875149/500000000000000000000 := by
  have h := Real.log_div_le_sum_range_add (x := (2200557288767191/37799442711232809 : ℝ)) (by norm_num) (by norm_num) 9
  rw [show (1+(2200557288767191/37799442711232809:ℝ))/(1-(2200557288767191/37799442711232809:ℝ)) = (20000000000000000/17799442711232809:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem entropyAtEndpoint :
    Real.binEntropy (2200557288767191/20000000000000000 : ℝ) ≤ Real.log 2 / 2 := by
  have hsplit : Real.log ((2200557288767191/20000000000000000 : ℝ)⁻¹) =
      3 * Real.log 2 + Real.log (2500000000000000/2200557288767191) := by
    rw [show ((2200557288767191/20000000000000000 : ℝ)⁻¹) = 2^3 * (2500000000000000/2200557288767191) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [Real.binEntropy, hsplit, show (1 - (2200557288767191/20000000000000000 : ℝ))⁻¹ = (20000000000000000/17799442711232809 : ℝ) by norm_num]
  linarith only [logTwoLower, logFirstRatioUpper, logSecondRatioUpper]

theorem target_bound : target_pred (2200557288767191/20000000000000000) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro p hp
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    (show p ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨hp.1.le, hp.2.le.trans (by norm_num)⟩)
    (show (2200557288767191/20000000000000000 : ℝ) ∈ Set.Icc 0 (2:ℝ)⁻¹ by constructor <;> norm_num) hp.2.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.binEntropy p / Real.log 2 ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hlog).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hmono.trans entropyAtEndpoint
  convert h using 1 <;> simp only [Real.binEntropy, Real.log_inv, div_eq_mul_inv] <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
