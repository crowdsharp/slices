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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b87-subset-sum-horowitz-sahni/ (exclude .lake/) -/


namespace SharpBounds

/-- Horowitz–Sahni meet-in-the-middle Subset Sum exponential base `Real.sqrt 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b : ℝ := Real.sqrt 2
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (b ≤ C)

theorem target_bound : target_pred (1414213562373096/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · apply Real.sqrt_le_iff.mpr
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
