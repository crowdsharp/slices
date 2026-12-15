import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-eb-delta-vs-rate`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Relative Distance δ vs. Elias–Bassalygo Rate Ceiling -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ m ∈ ({8, 16, 24} : Finset ℕ), x ≤ ((m : ℝ) / 64) ∧ 1 + ((1 - Real.sqrt (1 - 2 * ((m : ℝ) / 64))) / 2) * (Real.log ((1 - Real.sqrt (1 - 2 * ((m : ℝ) / 64))) / 2) / Real.log 2) + (1 - (1 - Real.sqrt (1 - 2 * ((m : ℝ) / 64))) / 2) * (Real.log (1 - (1 - Real.sqrt (1 - 2 * ((m : ℝ) / 64))) / 2) / Real.log 2) ≤ y

private theorem logLeft : (6931471813/5000000000:ℝ) ≤ Real.log (2000000000/499999999:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (1/999999999:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (1/999999999:ℝ)) / (1 - (1/999999999:ℝ)) = (500000000/499999999:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (2000000000/499999999:ℝ) = (500000000/499999999:ℝ) * (2:ℝ)^(2:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

private theorem logRight : (57536414357/200000000000:ℝ) ≤ Real.log (2000000000/1500000001:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (499999999/3500000001:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (499999999/3500000001:ℝ)) / (1 - (499999999/3500000001:ℝ)) = (2000000000/1500000001:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  linarith only [hlocal]

theorem target_point : pareto_pred (3/8) (188721877/1000000000) := by
  unfold pareto_pred
  refine ⟨by norm_num,by norm_num,24,by simp only [Finset.mem_insert,Finset.mem_singleton,or_true],by norm_num,?_ ⟩
  let radius : ℝ := (1 - Real.sqrt (1 - 2 * ((24:ℝ) / 64))) / 2
  change 1 + radius * (Real.log radius / Real.log 2) +
    (1 - radius) * (Real.log (1 - radius) / Real.log 2) ≤ (188721877/1000000000:ℝ)
  have hs : Real.sqrt (1-2*((24:ℝ)/64)) ≤ (500000001/1000000000:ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hu : (499999999/2000000000:ℝ) ≤ radius := by dsimp only [radius]; linarith only [hs]
  have hp : radius ≤ (2:ℝ)⁻¹ := by
    dsimp only [radius]
    linarith only [Real.sqrt_nonneg (1-2*((24:ℝ)/64))]
  have hm := Real.binEntropy_strictMonoOn.monotoneOn
    (show (499999999/2000000000:ℝ) ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨by norm_num,by norm_num⟩)
    (show radius ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨le_trans (by norm_num) hu,hp⟩) hu
  have hl : (1-(188721877/1000000000:ℝ))*Real.log 2 ≤ Real.binEntropy (499999999/2000000000:ℝ) := by
    unfold Real.binEntropy
    have hleft : ((499999999/2000000000:ℝ)⁻¹) = (2000000000/499999999:ℝ) := by norm_num
    have hright : (1-(499999999/2000000000:ℝ))⁻¹ = (2000000000/1500000001:ℝ) := by norm_num
    rw [hleft,hright]
    linarith only [logLeft,logRight,Real.log_two_lt_d9]
  have hh := hl.trans hm
  rw [Real.binEntropy,Real.log_inv,Real.log_inv] at hh
  have hdiv := (le_div_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).2 hh
  calc
    _ = 1 - (radius * -Real.log radius + (1-radius) * -Real.log (1-radius)) / Real.log 2 := by ring
    _ ≤ _ := by linarith only [hdiv]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
