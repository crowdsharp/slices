import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b74-pade-11-exp-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Error of diagonal `[1/1]` Padé approximant `(1 + x/2)/(1 - x/2)` to `e^x` at `x = 1`: `|exp 1 - 3| ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := 1
  (∑ j ∈ Finset.range 24, (1 : ℕ)) = 24 ∧
  (|Real.exp x - (1 + x / 2) / (1 - x / 2)| ≤ C)

theorem target_bound : target_pred (2817181717/10000000000) := by
  unfold target_pred
  dsimp
  constructor
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rfl
  · norm_num
    rw [abs_of_nonpos (by linarith only [Real.exp_one_lt_d9])]
    linarith only [Real.exp_one_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
