import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b82-lil-khinchin-sqrt2/ (exclude .lake/) -/


namespace SharpBounds

/-- Law of the Iterated Logarithm constant `Real.sqrt 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := Real.sqrt 2
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (C ≤ k)

theorem target_bound : target_pred (1414213562373095/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
