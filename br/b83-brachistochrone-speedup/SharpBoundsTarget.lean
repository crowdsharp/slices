import Mathlib.Analysis.Real.Pi.Bounds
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b83-brachistochrone-speedup/ (exclude .lake/) -/


namespace SharpBounds

/-- Cycloid variational constant `Real.sqrt Real.pi / 2 ≤ C` (`≈ 0.886227`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := Real.sqrt Real.pi / 2
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (r ≤ C)

theorem target_bound : target_pred (886226925452759/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · have h : Real.sqrt Real.pi ≤ 2 * (886226925452759/1000000000000000 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, Real.pi_lt_d20.le.trans (by norm_num)⟩
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
