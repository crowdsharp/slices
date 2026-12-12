import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ce/b59-center-pgroup-nontrivial/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Nontrivial Center of Finite `2`-Groups (order 8):
    every group of order 8 has center cardinality `≥ C` (exact `2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 8 →
    C ≤ (Nat.card (Subgroup.center G) : ℝ)

theorem target_bound : target_pred (2) := by
  intro G _ _ hG
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Nat.card G = 2 ^ 3 := by rw [Nat.card_eq_fintype_card, hG]; decide
  have hN : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [h]; decide)
  have hZ := IsPGroup.center_nontrivial (IsPGroup.of_card h)
  have hz : 2 ≤ Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hZ
  exact_mod_cast hz

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
