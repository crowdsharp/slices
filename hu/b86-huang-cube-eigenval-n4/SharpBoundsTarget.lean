import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hu/b86-huang-cube-eigenval-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Top eigenvalue of Huang's signed hypercube matrix `A₄`: `Real.sqrt 4 = 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 4
  (∑ j ∈ Finset.range 3, (1 : ℕ)) = 3 ∧
  (C ≤ Real.sqrt n)

theorem target_bound : target_pred (2) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
