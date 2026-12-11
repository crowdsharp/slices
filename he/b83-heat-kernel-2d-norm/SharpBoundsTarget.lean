import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b83-heat-kernel-2d-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D heat kernel peak at `t = 1`: `1 / (4 * Real.pi) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let t : ℝ := 1
  (∑ j ∈ Finset.range 14, (1 : ℕ)) = 14 ∧
  (C ≤ 1 / (4 * Real.pi * t))

theorem target_bound : target_pred (0.079577471545947) := by
  refine ⟨by simp,?_⟩
  simp only [mul_one]
  change (0.079577471545947:ℝ) ≤ 1/(4*Real.pi)
  have hp : 0 < 4*Real.pi := mul_pos (by norm_num) Real.pi_pos
  apply (le_div_iff₀ hp).2
  linarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
