import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b143-fubini-ordered-bell-n9/ (exclude .lake/) -/


namespace SharpBounds

/-- Fubini / Ordered Bell Number a(9) (n = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (9 + 1), ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * (j : ℤ) ^ 9) : ℝ)

theorem target_bound : target_pred (7087261) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
