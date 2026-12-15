import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

namespace CrowdSharpEntropy
set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
private theorem log_two_checked : (0.6931471805599453094172321214581 : ℝ) < Real.log (2) ∧
    Real.log (2) < (0.6931471805599453094172321214582 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num) 108
  have hs : (∑ i ∈ Finset.range 108, (1/2 : ℝ) ^ (i+1) / (i+1)) = (1091056151021497942882476665883828520569345032569561471823792059922129472393361/1574061298410115009199827767446199443375965483088595924151700793320281001164800 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs, show (1 - (1/2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  simp only [← sub_eq_add_neg] at h
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  norm_num at h1 h2
  constructor <;> linarith only [h1,h2]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
private theorem log_three_halves_checked : (0.4054651081081643819780131154643 : ℝ) < Real.log (3 / 2) ∧
    Real.log (3 / 2) < (0.4054651081081643819780131154644 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/3 : ℝ)) (by norm_num) 72
  have hs : (∑ i ∈ Finset.range 72, (1/3 : ℝ) ^ (i+1) / (i+1)) = (17124237748733442843372083665607938916221326783176373934935827629/42233566850258481887143721846201793695540178180282930998599166400 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs, show (1 - (1/3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  simp only [← sub_eq_add_neg] at h
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  norm_num at h1 h2
  constructor <;> linarith only [h1,h2]


private theorem log_ratio_bracket :
    (0.5849625007211561814537389439 : ℝ) ≤ Real.log (3/2) / Real.log 2 ∧
      Real.log (3/2) / Real.log 2 ≤ (0.5849625007211561814537389440 : ℝ) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ (0.5849625007211561814537389439 : ℝ) * 0.6931471805599453094172321214582 :=
        mul_le_mul_of_nonneg_left log_two_checked.2.le (by norm_num)
      _ ≤ (0.4054651081081643819780131154643 : ℝ) := by norm_num
      _ ≤ _ := log_three_halves_checked.1.le
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (0.4054651081081643819780131154644 : ℝ) := log_three_halves_checked.2.le
      _ ≤ (0.5849625007211561814537389440 : ℝ) * 0.6931471805599453094172321214581 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left log_two_checked.1.le (by norm_num)

private theorem log_add_identity : Real.log 3 = Real.log (3/2) + Real.log 2 := by
  rw [← Real.log_mul (by norm_num : (3/2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

theorem quarter_rate_bracket :
    (0.188721875540867136090304207 : ℝ) ≤ (3/4 : ℝ)*(Real.log 3 / Real.log 2)-1 ∧
    (3/4 : ℝ)*(Real.log 3 / Real.log 2)-1 ≤ (0.188721875540867136090304208 : ℝ) := by
  have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [log_add_identity, add_div, div_self hne]
  constructor
  · linarith only [log_ratio_bracket.1]
  · linarith only [log_ratio_bracket.2]

end CrowdSharpEntropy

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gv/b47-gv-rate-delta-quarter/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified lower bound `C ≤ 1 - H₂(1/4)` on the Gilbert–Varshamov
    rate at relative distance `δ = 1/4` (`1 - H₂(1/4) = (3/4) * log₂ 3 - 1 ≈ 0.1887218755`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h2 : ℝ := -((1 : ℝ) / 4) * (Real.log ((1 : ℝ) / 4) / Real.log 2) -
      ((3 : ℝ) / 4) * (Real.log ((3 : ℝ) / 4) / Real.log 2)
  (∀ p ∈ Set.Ioo (0 : ℝ) 1, -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) ≤ 1) ∧
  C ≤ 1 - h2

theorem target_bound : target_pred (0.188721875540867136090304207 : ℝ) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro p _
    have hh := (div_le_iff₀ hp).mpr (show Real.binEntropy p ≤ 1 * Real.log 2 by
      simpa using Real.binEntropy_le_log_two (p:=p))
    unfold Real.binEntropy at hh
    rw [Real.log_inv, Real.log_inv] at hh
    convert hh using 1 <;> ring
  · have h1 : Real.log ((1:ℝ)/4) = -2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, Real.log_four_eq, zero_sub, neg_mul]
    have h3 : Real.log ((3:ℝ)/4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    rw [h1, h3, sub_div, mul_div_assoc, mul_div_assoc, div_self hp.ne']
    convert CrowdSharpEntropy.quarter_rate_bracket.1 using 1 <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
