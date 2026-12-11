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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b83-green-laplace-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D Laplace Green's function factor `1 / (2 * Real.pi) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let g : ℝ := 1 / (2 * Real.pi)
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ g)

theorem target_bound : target_pred (0.159154943091895) := by
  refine ⟨by simp,?_⟩
  change (0.159154943091895:ℝ) ≤ 1/(2*Real.pi)
  have hp : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  apply (le_div_iff₀ hp).2
  linarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
