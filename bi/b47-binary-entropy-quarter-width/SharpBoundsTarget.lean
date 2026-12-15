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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b47-binary-entropy-quarter-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: rational enclosure of width `≤ C` around the binary entropy
    `H₂(1/4) = 2 - (3 / 4) * (Real.log 3 / Real.log 2) ≈ 0.811278124459`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∃ q : ℚ, |(2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2)) - (q : ℝ)| ≤ C

theorem target_bound : target_pred (1 / 10 ^ (24 : ℕ) : ℝ) := by
  refine ⟨by norm_num, (8112781244591328639096958 / 10000000000000000000000000 : ℚ), ?_⟩
  push_cast
  apply abs_le.mpr
  constructor
  · linarith only [CrowdSharpEntropy.quarter_rate_bracket.2]
  · linarith only [CrowdSharpEntropy.quarter_rate_bracket.1]

end SharpBounds

#print axioms SharpBounds.target_bound
