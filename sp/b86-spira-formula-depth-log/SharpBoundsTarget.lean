import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sp/b86-spira-formula-depth-log/ (exclude .lake/) -/


namespace SharpBounds

/-- Spira's formula-balancing depth constant `Real.log 2 / Real.log (3 / 2) ≤ C` (`≈ 1.70951`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let c : ℝ := Real.log 2 / Real.log (3 / 2)
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (c ≤ C)

theorem target_bound : target_pred (1709511293/1000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · let d : ℝ := 405465108/1000000000
    have he : Real.exp d ≤ 3/2 := by
      refine (Real.exp_bound' (show 0 ≤ d by norm_num [d]) (show d ≤ 1 by norm_num [d])
        (n := 14) (by decide)).trans ?_
      norm_num [d, Finset.sum_range_succ, Nat.factorial]
    have hl : d ≤ Real.log (3 / 2) := calc
      _ = Real.log (Real.exp d) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) he
    have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hpos]
    have hu : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
    dsimp only [d] at hl
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
