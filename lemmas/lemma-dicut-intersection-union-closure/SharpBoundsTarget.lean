/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_dicut_intersection_union_closure/ -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Crossing Dicut Shore Intersection & Union Closure Lemma (`lemma-dicut-intersection-union-closure`): If no arc enters X from V \ X and no arc enters Y from V \ Y, then no arc can enter X ∩ Y or X ∪ Y from their complements. -/
def lemma_dicut_intersection_union_closure_spec : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool) (X Y : Finset (Fin n)),
    (∀ u ∈ X, ∀ v ∉ X, arc v u = false) →
    (∀ u ∈ Y, ∀ v ∉ Y, arc v u = false) →
    (∀ u ∈ (X ∩ Y), ∀ v ∉ (X ∩ Y), arc v u = false) ∧
    (∀ u ∈ (X ∪ Y), ∀ v ∉ (X ∪ Y), arc v u = false)

theorem target_lemma : lemma_dicut_intersection_union_closure_spec := by
  intro n arc X Y hX hY
  constructor
  · intro u hu v hv
    obtain ⟨huX,huY⟩ := Finset.mem_inter.mp hu
    by_cases hvX : v ∈ X
    · exact hY u huY v (fun hvY => hv (Finset.mem_inter.mpr ⟨hvX,hvY⟩))
    · exact hX u huX v hvX
  · intro u hu v hv
    have hvX : v ∉ X := fun h => hv (Finset.mem_union.mpr (Or.inl h))
    have hvY : v ∉ Y := fun h => hv (Finset.mem_union.mpr (Or.inr h))
    rcases Finset.mem_union.mp hu with huX | huY
    · exact hX u huX v hvX
    · exact hY u huY v hvY

#print axioms target_lemma

end CrowdSharp.Lemmas
