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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b83-modica-mortola-tension/ (exclude .lake/) -/


namespace SharpBounds

/-- Modica–Mortola Γ-limit surface tension `2 * Real.sqrt 2 / 3 ≥ C` (`≈ 0.942809`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let s : ℝ := (2 * Real.sqrt 2) / 3
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ s)

theorem target_bound : target_pred (942809041582063/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · have h : (942809041582063/1000000000000000 : ℝ) * 3 / 2 ≤ Real.sqrt 2 := by
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
