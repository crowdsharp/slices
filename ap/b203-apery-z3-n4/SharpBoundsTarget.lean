import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ap/b203-apery-z3-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Apéry ζ(3) Number A_4 (n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (4 + 1), (Nat.choose 4 k) ^ 2 * (Nat.choose (4 + k) k) ^ 2 : ℕ) : ℝ)

theorem target_bound : target_pred (33001) := by
  unfold target_pred
  have hA : (∑ k ∈ Finset.range (4+1), (Nat.choose 4 k)^2*(Nat.choose (4+k) k)^2) = 33001 := by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  rw [hA]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
