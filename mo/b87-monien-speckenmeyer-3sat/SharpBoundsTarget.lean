import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b87-monien-speckenmeyer-3sat/ (exclude .lake/) -/


namespace SharpBounds

/-- Monien–Speckenmeyer deterministic 3-SAT branching base `(1 + Real.sqrt 5) / 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (φ ≤ C)

theorem target_bound : target_pred (1618033988749895/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · have h : Real.sqrt 5 ≤ 2 * (1618033988749895/1000000000000000 : ℝ) - 1 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
