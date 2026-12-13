import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b28-erdos-straus-mod840-survivors/ (exclude .lake/) -/


namespace SharpBounds

/-- Locked Mathlib-bound specification for b28-erdos-straus-mod840-survivors. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ (({1, 121, 169, 289, 361, 529} : Finset ℕ).card : ℝ) ≤ C

theorem target_bound : target_pred (6) := by
  have h : ({1, 121, 169, 289, 361, 529} : Finset ℕ).card = 6 := by decide
  unfold target_pred
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
