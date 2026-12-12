import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b59-commutator-index-abelian/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Commutativity of Groups of Order `p² = 9`:
    every group of order 9 is abelian (`C * |G| ≤ 9`, i.e., `C ≤ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 9 →
    (∀ a b : G, a * b = b * a) ∧ C * (Fintype.card G : ℝ) ≤ 9

theorem target_bound : target_pred (1) := by
  intro G _ _ hG
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : Nat.card G = 3 ^ 2 := by rw [Nat.card_eq_fintype_card, hG]; decide
  refine ⟨(IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm, ?_⟩
  rw [hG]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
