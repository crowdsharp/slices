import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ap/b203-apery-z2-n10/ (exclude .lake/) -/


namespace SharpBounds

/-- Apéry ζ(2) Number a_10 (n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (10 + 1), (Nat.choose 10 k) ^ 2 * Nat.choose (10 + k) k : ℕ) : ℝ)

theorem target_bound : target_pred (970336269) := by
  unfold target_pred
  have hsum : (∑ k ∈ Finset.range (10 + 1), (Nat.choose 10 k) ^ 2 * Nat.choose (10 + k) k : ℕ) = 970336269 := of_decide_eq_true rfl
  rw [hsum]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
