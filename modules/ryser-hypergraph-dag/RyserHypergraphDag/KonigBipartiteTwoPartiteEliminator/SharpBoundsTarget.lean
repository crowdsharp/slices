import RyserHypergraphDag.Specs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace RyserHypergraphDag.KonigBipartiteTwoPartiteEliminator


theorem konig_bipartite_ryser_r2_ok : RyserHypergraphDag.Specs.KonigBipartiteTwoPartiteEliminatorSpec := by
  classical
  intro m E edge ν _ hν
  let link (a b : Fin m) := ∃ e : Fin E, edge e 0 = a ∧ edge e 1 = b
  let N (S : Finset (Fin m)) : Finset (Fin m) :=
    Finset.univ.filter fun b => ∃ a ∈ S, link a b
  let deficiency (S : Finset (Fin m)) : ℤ := (S.card : ℤ) - (N S).card
  obtain ⟨L, _, hmax⟩ := (Finset.univ : Finset (Finset (Fin m))).exists_max_image deficiency
    ⟨∅, Finset.mem_univ _⟩
  have nonneg : 0 ≤ deficiency L := by
    simpa [deficiency, N] using hmax ∅ (Finset.mem_univ _)
  let d := L.card - (N L).card
  have hNL : (N L).card ≤ L.card := by
    dsimp [deficiency] at nonneg
    omega
  have hdef (S : Finset (Fin m)) : S.card ≤ (N S).card + d := by
    have h := hmax S (Finset.mem_univ _)
    dsimp [deficiency] at h
    dsimp [d]
    omega
  let R (a : Fin m) (b : Fin m ⊕ Fin d) : Prop := Sum.elim (link a) (fun _ => True) b
  have hall (S : Finset (Fin m)) :
      S.card ≤ (Finset.univ.filter fun b => ∃ a ∈ S, R a b).card := by
    by_cases hS : S.Nonempty
    · have he : (Finset.univ.filter fun b => ∃ a ∈ S, R a b) =
          (N S).disjSum (Finset.univ : Finset (Fin d)) := by
        ext b
        cases b with
        | inl b => simp [R, N]
        | inr b => simpa [R, Finset.Nonempty] using hS
      rw [he, Finset.card_disjSum]
      simpa using hdef S
    · have he := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [he]
  let rights (a : Fin m) : Finset (Fin m ⊕ Fin d) := Finset.univ.filter (R a)
  have hallUnion (S : Finset (Fin m)) : S.card ≤ (S.biUnion rights).card := by
    have same : S.biUnion rights = Finset.univ.filter (fun b => ∃ a ∈ S, R a b) := by
      ext b
      simp [rights]
    rw [same]
    exact hall S
  obtain ⟨f, hf, hfMem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective rights).mp hallUnion
  have hfR (a : Fin m) : R a (f a) := (Finset.mem_filter.mp (hfMem a)).2
  let realLeft : Finset (Fin m) := Finset.univ.filter fun a => ∃ b, f a = Sum.inl b
  have dummyCap : realLeftᶜ.card ≤ d := by
    have hsub : (realLeftᶜ.image f) ⊆
        (∅ : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin d)) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hnot : ¬∃ b, f a = Sum.inl b := by
        simpa [realLeft] using ha
      cases hfb : f a with
      | inl b => exact (hnot ⟨b, hfb⟩).elim
      | inr b => simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf, Finset.card_disjSum] at hc
    simpa using hc
  have realCap : m ≤ realLeft.card + d := by
    have h := Finset.card_add_card_compl realLeft
    rw [Fintype.card_fin] at h
    omega
  have takeEdge (a : realLeft) : ∃ e, edge e 0 = a.val ∧ f a.val = Sum.inl (edge e 1) := by
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp a.property).2
    have h := hfR a.val
    rw [hb] at h
    change link a.val b at h
    obtain ⟨e, ha, he⟩ := h
    exact ⟨e, ha, hb.trans (congrArg Sum.inl he.symm)⟩
  let g (a : realLeft) := Classical.choose (takeEdge a)
  have gLeft (a : realLeft) : edge (g a) 0 = a.val := (Classical.choose_spec (takeEdge a)).1
  have gRight (a : realLeft) : f a.val = Sum.inl (edge (g a) 1) := (Classical.choose_spec (takeEdge a)).2
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    rw [← gLeft a, ← gLeft b, h]
  let S : Finset (Fin E) := Finset.univ.image g
  have hSCard : S.card = realLeft.card := by
    simp [S, Finset.card_image_of_injective _ hg]
  have hMatch : S.card ≤ ν := hν S (by
    intro e he e' he' hne p hbad
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    apply hne
    apply congrArg g
    apply Subtype.ext
    fin_cases p
    · exact (gLeft a).symm.trans (hbad.trans (gLeft b))
    · apply hf
      rw [gRight, gRight]
      exact congrArg Sum.inl hbad)
  let C (p : Fin 2) := if p = 0 then Lᶜ else N L
  refine ⟨C, ?_, ?_⟩
  · have hl := Finset.card_add_card_compl L
    rw [Fintype.card_fin] at hl
    simp [C, Fin.sum_univ_two]
    dsimp [d] at realCap
    omega
  · intro e
    by_cases he : edge e 0 ∈ L
    · refine ⟨1, ?_⟩
      have hb : edge e 1 ∈ N L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge e 0, he, e, rfl, rfl⟩
      simpa [C] using hb
    · exact ⟨0, by simpa [C] using he⟩

end RyserHypergraphDag.KonigBipartiteTwoPartiteEliminator
