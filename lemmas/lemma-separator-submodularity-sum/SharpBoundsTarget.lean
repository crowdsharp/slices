/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_separator_submodularity_sum/ -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Directed Vertex-Cut Neighborhood Submodularity (|N⁺(X ∩ Y)| + |N⁺(X ∪ Y)| ≤ |N⁺(X)| + |N⁺(Y)|) (`lemma-separator-submodularity-sum`): Every vertex v ∈ N⁺(X ∪ Y) belongs to N⁺(X) ∪ N⁺(Y), while every v ∈ N⁺(X ∩ Y) either lies outside X ∪ Y (so in N⁺(X) ∩ N⁺(Y)) or lies in (X \ Y) ∪ (Y \ X) while already counted once in N⁺(Y) or N⁺(X) and absent from N⁺(X ∪ Y)! -/
def lemma_separator_submodularity_sum_spec : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool) (X Y : Finset (Fin n)),
    let Nout := fun A : Finset (Fin n) =>
      Finset.univ.filter (fun v : Fin n => v ∉ A ∧ ∃ u ∈ A, arc u v = true)
    (Nout (X ∩ Y)).card + (Nout (X ∪ Y)).card ≤ (Nout X).card + (Nout Y).card

theorem target_lemma : lemma_separator_submodularity_sum_spec := by
  intro n arc X Y
  classical
  let N (A : Finset (Fin n)) := Finset.univ.filter (fun v => v∉A ∧ ∃ u∈A, arc u v=true)
  let F (A : Finset (Fin n)) := A ∪ N A
  change (N (X∩Y)).card + (N (X∪Y)).card ≤ (N X).card + (N Y).card
  have hc (A : Finset (Fin n)) : (F A).card = A.card+(N A).card := by
    apply Finset.card_union_of_disjoint
    exact Finset.disjoint_left.mpr (fun v hv hh => (Finset.mem_filter.mp hh).2.1 hv)
  have hmem (A : Finset (Fin n)) (v : Fin n) :
      v∈F A ↔ v∈A ∨ ∃ u∈A, arc u v=true := by
    simp only [F,N,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hu : F (X∪Y) = (F X) ∪ (F Y) := by
    ext v
    simp only [hmem,Finset.mem_union]
    constructor
    · rintro ((h|h)|⟨u,h|h,ha⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨u,h,ha⟩)
      · exact Or.inr (Or.inr ⟨u,h,ha⟩)
    · rintro ((h|⟨u,h,ha⟩)|(h|⟨u,h,ha⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨u,Or.inl h,ha⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨u,Or.inr h,ha⟩
  have hi : F (X∩Y) ⊆ (F X) ∩ (F Y) := by
    intro v hv
    simp only [hmem,Finset.mem_inter] at hv ⊢
    rcases hv with ⟨hx,hy⟩|⟨u,⟨hx,hy⟩,ha⟩
    · exact ⟨Or.inl hx,Or.inl hy⟩
    · exact ⟨Or.inr ⟨u,hx,ha⟩,Or.inr ⟨u,hy,ha⟩⟩
  have hh := Finset.card_le_card hi
  have hU := Finset.card_union_add_card_inter (F X) (F Y)
  have hV := Finset.card_union_add_card_inter X Y
  rw [← hu] at hU
  rw [hc (X∪Y),hc X,hc Y] at hU
  rw [hc (X∩Y)] at hh
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
