/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TtcIndividualRationalityRankRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TtcIndividualRationalityRankRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tt/ttc-individual-rationality-rank-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — TTC Individual Rationality Guarantee (Every Agent Receives House Ranked ≤ Initial Endowment Rank: rk_i(σ*(i)) ≤ C · rk_i(i), C = 1) (`ttc-individual-rationality-rank-ratio`):
    Exact sharp individual-rationality constant C = 1 for all strict-core allocations. -/
def TtcIndividualRationalityRankRatioBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (rk : Fin n → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)),
    1 ≤ n →
    (∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      S.Nonempty → (∀ i ∈ S, τ i ∈ S) →
      (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) → (∀ i ∈ S, τ i = σ i)) →
    ∀ i : Fin n, ((rk i (σ i)).val : ℝ) ≤ C * ((rk i i).val : ℝ)

theorem target_bound : TtcIndividualRationalityRankRatioBound 1 := by
  intro n rk σ _ hcore i
  rw [one_mul]
  by_cases h : rk i i ≤ rk i (σ i)
  · have he : i = σ i := hcore {i} (Equiv.refl _) (by simp)
      (by simp) (by simpa using h) i (by simp)
    rw [← he]
  · exact_mod_cast (le_of_lt (lt_of_not_ge h) : (rk i (σ i)).val ≤ (rk i i).val)

theorem coefficient_floor {C : ℝ} (h : TtcIndividualRationalityRankRatioBound C) :
    1 ≤ C := by
  have hc := h 2 (fun _ => Equiv.refl _) (Equiv.refl _) (by decide) ?_ (1 : Fin 2)
  · simpa using hc
  · intro S τ _ hS hle i hi
    by_contra hne
    fin_cases i
    · have h0 : (τ 0).val ≤ 0 := hle 0 hi
      apply hne
      change τ 0 = 0
      apply Fin.ext
      change (τ 0).val = 0
      omega
    · change τ 1 ≠ 1 at hne
      have ht : τ 1 = 0 := by
        have h := (τ 1).isLt
        have hn : (τ 1).val ≠ 1 := fun he => hne (Fin.ext he)
        apply Fin.ext
        change (τ 1).val = 0
        omega
      have hzero : (0 : Fin 2) ∈ S := ht ▸ hS 1 hi
      have h0 : (τ 0).val ≤ 0 := hle 0 hzero
      have ht0 : τ 0 = 0 := Fin.ext (by omega)
      have he := τ.injective (ht.trans ht0.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) he

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
