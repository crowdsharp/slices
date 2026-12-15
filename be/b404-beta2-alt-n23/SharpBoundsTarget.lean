import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b404-beta2-alt-n23/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 23) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 23, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

private noncomputable def betaTerm (j : ℕ) : ℝ := ((-1 : ℝ)^j) / (((2*j+1) : ℝ)^2)

private theorem beta_eval_0 : (Finset.range 0).sum betaTerm = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem beta_eval_4 : (Finset.range 4).sum betaTerm = 10016/11025 := by
  rw [Finset.sum_range_succ betaTerm 3, Finset.sum_range_succ betaTerm 2, Finset.sum_range_succ betaTerm 1, Finset.sum_range_succ betaTerm 0, beta_eval_0]
  norm_num [betaTerm]

private theorem beta_eval_8 : (Finset.range 8).sum betaTerm = 1854623872/2029052025 := by
  rw [Finset.sum_range_succ betaTerm 7, Finset.sum_range_succ betaTerm 6, Finset.sum_range_succ betaTerm 5, Finset.sum_range_succ betaTerm 4, beta_eval_4]
  norm_num [betaTerm]

private theorem beta_eval_12 : (Finset.range 12).sum betaTerm = 102476291858462752/111983464450883025 := by
  rw [Finset.sum_range_succ betaTerm 11, Finset.sum_range_succ betaTerm 10, Finset.sum_range_succ betaTerm 9, Finset.sum_range_succ betaTerm 8, beta_eval_8]
  norm_num [betaTerm]

private theorem beta_eval_16 : (Finset.range 16).sum betaTerm = 18642496069331249273291264/20363658289350325129805625 := by
  rw [Finset.sum_range_succ betaTerm 15, Finset.sum_range_succ betaTerm 14, Finset.sum_range_succ betaTerm 13, Finset.sum_range_succ betaTerm 12, beta_eval_12]
  norm_num [betaTerm]

private theorem beta_eval_20 : (Finset.range 20).sum betaTerm = 25526454212104235663244470816/27877848198120595102703900625 := by
  rw [Finset.sum_range_succ betaTerm 19, Finset.sum_range_succ betaTerm 18, Finset.sum_range_succ betaTerm 17, Finset.sum_range_succ betaTerm 16, beta_eval_16]
  norm_num [betaTerm]

private theorem beta_eval_23 : (Finset.range 23).sum betaTerm = 79388006801494454461345825067051129/86649063556104291959776080101705625 := by
  rw [Finset.sum_range_succ betaTerm 22, Finset.sum_range_succ betaTerm 21, Finset.sum_range_succ betaTerm 20, beta_eval_20]
  norm_num [betaTerm]

theorem target_bound : target_pred (79388006801494454461345825067051129/86649063556104291959776080101705625) := by
  change (79388006801494454461345825067051129/86649063556104291959776080101705625 : ℝ) ≤ (Finset.range 23).sum betaTerm
  exact le_of_eq beta_eval_23.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
