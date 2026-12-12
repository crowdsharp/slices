import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under a4/b59-a4-no-order6-subgroup/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Converse-of-Lagrange Counterexample in `A_4`:
    `A_4` has order 12 and NO subgroup of order 6 (`C ≤ 12`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (Fintype.card (alternatingGroup (Fin 4)) : ℝ) ∧
  ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6

theorem target_bound : target_pred (12) := by
  constructor
  · rw [card_alternatingGroup]
    norm_num [Nat.factorial]
  rintro ⟨H, hH⟩
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]
    norm_num [Nat.card_eq_fintype_card, Nat.factorial]
  have hindex : H.index = 2 := by
    have h := H.card_mul_index
    rw [hH, hcard] at h
    omega
  have htop : H = ⊤ := by
    refine top_unique ?_
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    have ho : ((g : Equiv.Perm (Fin 4)) ^ 3) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (Equiv.Perm.IsThreeCycle.orderOf hg))
    have hg3 : g ^ 3 = 1 := by
      apply Subtype.ext
      exact ho
    have hg2 : g ^ 2 ∈ H := by
      apply H.pow_mem_of_index_ne_zero_of_dvd (n := 2) (by rw [hindex]; decide)
      intro m hm hlim
      rw [hindex] at hlim
      have h : m = 1 ∨ m = 2 := by omega
      rcases h with rfl | rfl <;> decide
    have hg4 := H.pow_mem hg2 2
    rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_add, hg3, pow_one, one_mul] at hg4
    exact hg4
  have htopcard : Nat.card H = Nat.card (alternatingGroup (Fin 4)) := by
    rw [htop, Subgroup.card_top]
  rw [hH, hcard] at htopcard
  contradiction

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
