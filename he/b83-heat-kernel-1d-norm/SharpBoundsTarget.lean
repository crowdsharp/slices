import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b83-heat-kernel-1d-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- 1D heat kernel peak at `t = 1`: `1 / Real.sqrt (4 * Real.pi) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let t : ℝ := 1
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ 1 / Real.sqrt (4 * Real.pi * t))

theorem target_bound : target_pred (0.282094791773878) := by
  refine ⟨by simp,?_⟩
  simp only [mul_one]
  change (0.282094791773878:ℝ) ≤ 1 / Real.sqrt (4 * Real.pi)
  have hp : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  apply (le_div_iff₀ (Real.sqrt_pos.2 hp)).2
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 1)).1
  rw [mul_pow,Real.sq_sqrt hp.le]
  nlinarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
