import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b163-large-schroder-n12/ (exclude .lake/) -/


namespace SharpBounds

/-- Large Schröder Number S_12 (n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (12 + 1), (Nat.choose (12 + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) : ℝ)

theorem target_bound : target_pred (27297738) := by
  unfold target_pred
  have hsum : (∑ k ∈ Finset.range (12 + 1), (Nat.choose (12 + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) = 27297738 := of_decide_eq_true rfl
  rw [hsum]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
