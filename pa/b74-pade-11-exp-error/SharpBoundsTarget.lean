/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b74-pade-11-exp-error/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem exp_one_enclosure :
    (2.71828182845904523534 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (2.71828182845904523537 : ℝ) := by
  have h := abs_le.mp Real.exp_one_near_20
  norm_num at h
  constructor <;> linarith

namespace SharpBounds

/-- Error of diagonal `[1/1]` Padé approximant `(1 + x/2)/(1 - x/2)` to `e^x` at `x = 1`: `|exp 1 - 3| ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := 1
  (∑ j ∈ Finset.range 24, (1 : ℕ)) = 24 ∧
  (|Real.exp x - (1 + x / 2) / (1 - x / 2)| ≤ C)

theorem target_bound : target_pred 0.28171817154095476466 := by
  unfold target_pred
  constructor
  · simp
  · rw [show (1 + (1:ℝ) / 2) / (1 - 1 / 2) = 3 by norm_num]
    change |Real.exp 1 - 3| ≤ _
    rw [abs_of_neg (by linarith [exp_one_enclosure.2] : Real.exp 1 - 3 < 0)]
    linarith [exp_one_enclosure.1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
