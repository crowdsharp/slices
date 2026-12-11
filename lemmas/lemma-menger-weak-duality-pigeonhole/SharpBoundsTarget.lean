/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_menger_weak_duality_pigeonhole/ -/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic.Choose

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Menger Weak Duality: k Internally Vertex-Disjoint s-t Paths Require ≥ k Vertices in Every s-t Separator (`lemma-menger-weak-duality-pigeonhole`): Choosing one internal hit x_r ∈ P_r ∩ S on each of k internally vertex-disjoint s-t paths produces an injective map Fin k → S, proving k ≤ |S|. -/
def lemma_menger_weak_duality_pigeonhole_spec : Prop :=
  ∀ (n k : ℕ) (I : Fin k → Finset (Fin n)) (S : Finset (Fin n)),
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂)) →
    (∀ r : Fin k, ((I r) ∩ S).Nonempty) →
    k ≤ S.card

private theorem weak (n k : ℕ) (I : Fin k → Finset (Fin n)) (S : Finset (Fin n))
    (hd : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂))
    (hS : ∀ r : Fin k, ((I r)∩S).Nonempty) : k ≤ S.card := by
  classical
  choose f hf using hS
  have hfS : Set.MapsTo f (Finset.univ : Finset (Fin k)) S :=
    fun r _ => (Finset.mem_inter.mp (hf r)).2
  have hi : Set.InjOn f (Finset.univ : Finset (Fin k)) := by
    intro r _ t _ he
    by_contra hn
    have hr := (Finset.mem_inter.mp (hf r)).1
    have ht := (Finset.mem_inter.mp (hf t)).1
    exact Finset.disjoint_left.mp (hd r t hn) hr (he.symm ▸ ht)
  simpa using Finset.card_le_card_of_injOn f hfS hi

theorem target_lemma : lemma_menger_weak_duality_pigeonhole_spec := weak

#print axioms target_lemma

end CrowdSharp.Lemmas
