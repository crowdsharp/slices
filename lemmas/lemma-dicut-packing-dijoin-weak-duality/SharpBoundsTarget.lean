/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_dicut_packing_dijoin_weak_duality/ -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Lucchesi–Younger Weak Duality (k Disjoint Dicuts & Dijoin J ⟹ k ≤ |J|) (`lemma-dicut-packing-dijoin-weak-duality`): Every dijoin J must select at least one arc from each of k pairwise disjoint non-empty dicuts, forcing k ≤ |J|. -/
def lemma_dicut_packing_dijoin_weak_duality_spec : Prop :=
  ∀ (m k : ℕ) (D : Fin k → Finset (Fin m)) (J : Finset (Fin m)),
    (∀ r s : Fin k, r ≠ s → Disjoint (D r) (D s)) →
    (∀ r : Fin k, (J ∩ D r).Nonempty) →
    k ≤ J.card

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

theorem target_lemma : lemma_dicut_packing_dijoin_weak_duality_spec := by
  intro m k D J hDis hHit
  exact packing D J hDis hHit

#print axioms target_lemma

end CrowdSharp.Lemmas
