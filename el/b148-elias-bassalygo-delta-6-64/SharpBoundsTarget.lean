import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under el/b148-elias-bassalygo-delta-6-64/ (exclude .lake/) -/


namespace SharpBounds

/-- Elias–Bassalygo Rate Ceiling at δ = 6/64 (δ = 6/64 ≈ 0.0938). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let δ : ℝ := (6 : ℝ) / 64
  let j : ℝ := (1 - Real.sqrt (1 - 2 * δ)) / 2
  1 + j * (Real.log j / Real.log 2) + (1 - j) * (Real.log (1 - j) / Real.log 2) ≤ C

private theorem logLeft : (300970766497/100000000000:ℝ) ≤ Real.log (2000000000/98612181:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (26387819/223612181:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (26387819/223612181:ℝ)) / (1 - (26387819/223612181:ℝ)) = (125000000/98612181:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  have he : (2000000000/98612181:ℝ) = (125000000/98612181:ℝ) * (2:ℝ)^(4:ℕ) := by norm_num
  rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  linarith only [hlocal, Real.log_two_gt_d9]

private theorem logRight : (50563129969/1000000000000:ℝ) ≤ Real.log (2000000000/1901387819:ℝ) := by
  have hlocal := Real.sum_range_le_log_div (x := (98612181/3901387819:ℝ)) (by norm_num) (by norm_num) 11
  have series_arg_hlocal : (1 + (98612181/3901387819:ℝ)) / (1 - (98612181/3901387819:ℝ)) = (2000000000/1901387819:ℝ) := by norm_num
  rw [series_arg_hlocal] at hlocal
  norm_num [Finset.sum_range_succ] at hlocal
  linarith only [hlocal]

theorem target_bound : target_pred (143311613/200000000) := by
  unfold target_pred
  dsimp only
  let radius : ℝ := (1 - Real.sqrt (1 - 2 * ((6:ℝ) / 64))) / 2
  change 1 + radius * (Real.log radius / Real.log 2) +
    (1 - radius) * (Real.log (1 - radius) / Real.log 2) ≤ (143311613/200000000:ℝ)
  have hs : Real.sqrt (1-2*((6:ℝ)/64)) ≤ (901387819/1000000000:ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hu : (98612181/2000000000:ℝ) ≤ radius := by dsimp only [radius]; linarith only [hs]
  have hp : radius ≤ (2:ℝ)⁻¹ := by
    dsimp only [radius]
    linarith only [Real.sqrt_nonneg (1-2*((6:ℝ)/64))]
  have hm := Real.binEntropy_strictMonoOn.monotoneOn
    (show (98612181/2000000000:ℝ) ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨by norm_num,by norm_num⟩)
    (show radius ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨le_trans (by norm_num) hu,hp⟩) hu
  have hl : (1-(143311613/200000000:ℝ))*Real.log 2 ≤ Real.binEntropy (98612181/2000000000:ℝ) := by
    unfold Real.binEntropy
    have hleft : ((98612181/2000000000:ℝ)⁻¹) = (2000000000/98612181:ℝ) := by norm_num
    have hright : (1-(98612181/2000000000:ℝ))⁻¹ = (2000000000/1901387819:ℝ) := by norm_num
    rw [hleft,hright]
    linarith only [logLeft,logRight,Real.log_two_lt_d9]
  have hh := hl.trans hm
  rw [Real.binEntropy,Real.log_inv,Real.log_inv] at hh
  have hdiv := (le_div_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).2 hh
  calc
    _ = 1 - (radius * -Real.log radius + (1-radius) * -Real.log (1-radius)) / Real.log 2 := by ring
    _ ≤ _ := by linarith only [hdiv]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
