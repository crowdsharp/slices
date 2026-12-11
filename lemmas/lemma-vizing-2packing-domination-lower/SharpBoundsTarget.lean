import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Jacobson–Kinch 2-Packing Domination Lower Bound (γ(G □ H) ≥ ρ₂(G) · γ(H)) (`lemma-vizing-2packing-domination-lower`): Proves γ(G □ H) ≥ ρ₂(G) · γ(H), immediately establishing Vizing's Conjecture whenever ρ₂(G) = γ(G) (including all trees and block graphs). -/
def lemma_vizing_2packing_domination_lower_spec : Prop :=
  ∀ (m n p kH : ℕ) (adjG : Fin m → Fin m → Bool) (adjH : Fin n → Fin n → Bool)
    (centers : Fin p → Fin m) (D : Finset (Fin m × Fin n)),
    (∀ r₁ r₂ : Fin p, r₁ ≠ r₂ → ∀ x : Fin m,
      ¬ ((x = centers r₁ ∨ adjG (centers r₁) x = true) ∧
         (x = centers r₂ ∨ adjG (centers r₂) x = true))) →
    (∀ DH : Finset (Fin n),
      (∀ v : Fin n, v ∈ DH ∨ ∃ v' ∈ DH, adjH v v' = true) → kH ≤ DH.card) →
    (∀ (u : Fin m) (v : Fin n),
      (u, v) ∈ D ∨
      (∃ u' : Fin m, (u', v) ∈ D ∧ adjG u u' = true) ∨
      (∃ v' : Fin n, (u, v') ∈ D ∧ adjH v v' = true)) →
    p * kH ≤ D.card

theorem target_lemma : lemma_vizing_2packing_domination_lower_spec := by
  classical
  intro m n p k G H f D sep lower dom
  let S (r : Fin p) := D.filter (fun q => q.1=f r ∨ G (f r) q.1 = true)
  have per (r : Fin p) : k ≤ (S r).card := by
    apply le_trans (lower ((S r).image Prod.snd) ?_) Finset.card_image_le
    intro y
    have hit (u : Fin m) (v : Fin n) (hd : (u,v)∈D) (hu : u=f r ∨ G (f r) u=true) : v∈(S r).image Prod.snd :=
      Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨hd,hu⟩,rfl⟩
    rcases dom (f r) y with h|⟨u,hu,ha⟩|⟨v,hv,ha⟩
    · exact Or.inl (hit _ _ h (Or.inl rfl))
    · exact Or.inl (hit _ _ hu (Or.inr ha))
    · exact Or.inr ⟨v,hit _ _ hv (Or.inl rfl),ha⟩
  have hd : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact sep i j hij q.1 ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
  have sub : Finset.univ.biUnion S ⊆ D := fun q h => by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hi).1
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [← Finset.card_biUnion hd] at sum
  simpa using sum.trans (Finset.card_le_card sub)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
