/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LucchesiYoungerPackingCoverRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LucchesiYoungerPackingCoverRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/lucchesi-younger-packing-cover-ratio/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Dicut Packing-to-Dijoin Weak Duality Ratio (k ≤ C · |J|) (`lucchesi-younger-packing-cover-ratio`):
    Exact sharp weak-duality constant C = 1 between disjoint dicut packings and dijoins. -/
def LucchesiYoungerPackingCoverRatioBound (C : ℝ) : Prop :=
  ∀ (m k : ℕ) (D : Fin k → Finset (Fin m)) (J : Finset (Fin m)),
    (∀ r s : Fin k, r ≠ s → Disjoint (D r) (D s)) →
    (∀ r : Fin k, (J ∩ D r).Nonempty) →
    (k : ℝ) ≤ C * (J.card : ℝ)

private theorem packing {m k : ℕ} (D : Fin k → Finset (Fin m)) (J : Finset (Fin m))
    (hDis : ∀ r s : Fin k, r ≠ s → Disjoint (D r) (D s))
    (hHit : ∀ r : Fin k, (J ∩ D r).Nonempty) : k ≤ J.card := by
  classical
  choose f hf using hHit
  have hMap : Set.MapsTo f (↑(Finset.univ : Finset (Fin k))) (↑J) :=
    fun i _ => (Finset.mem_inter.mp (hf i)).1
  have hInj : Set.InjOn f (↑(Finset.univ : Finset (Fin k))) := by
    intro a _ b _ h
    by_contra! hne
    have h₁ := (Finset.mem_inter.mp (hf a)).2
    have h₂ := (Finset.mem_inter.mp (hf b)).2
    rw [h] at h₁
    exact (Finset.disjoint_left.mp (hDis a b hne)) h₁ h₂
  simpa using Finset.card_le_card_of_injOn f hMap hInj

theorem target_bound : LucchesiYoungerPackingCoverRatioBound 1 := by
  intro m k D J hDis hHit
  rw [one_mul]
  exact Nat.cast_le.mpr (packing D J hDis hHit)

theorem coefficient_floor (C : ℝ) (h : LucchesiYoungerPackingCoverRatioBound C) : 1 ≤ C := by
  have hh := h 1 1 (fun _ => {0}) {0} (fun r s hrs => (hrs (Subsingleton.elim r s)).elim)
    (fun _ => ⟨0, by simp⟩)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
