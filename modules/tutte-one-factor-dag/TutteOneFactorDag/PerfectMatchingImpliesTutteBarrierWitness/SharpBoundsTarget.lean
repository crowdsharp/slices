import TutteOneFactorDag.Specs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card

namespace TutteOneFactorDag.PerfectMatchingImpliesTutteBarrierWitness

private theorem even_card_of_involutive {α : Type*} [DecidableEq α] (f : α → α)
    (hi : Function.Involutive f) (hne : ∀ x, f x ≠ x) (s : Finset α)
    (hclosed : ∀ x ∈ s, f x ∈ s) : s.card % 2 = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha⟩ := hs
      let B : Finset α := {a, f a}
      let T := s \ B
      have hb : B ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (hclosed a ha))
      have hbn : B.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
      have hc : ∀ x ∈ T, f x ∈ T := by
        intro x hx
        obtain ⟨hxs,hxB⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hclosed x hxs, fun h => ?_⟩
        rcases Finset.mem_insert.mp h with h | h
        · have he : x = f a := by simpa only [hi x] using congrArg f h
          exact hxB (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he))
        · have he : x = a := hi.injective (Finset.mem_singleton.mp h)
          exact hxB (Finset.mem_insert.mpr (Or.inl he))
      have hp := ih T (Finset.sdiff_ssubset hb hbn) hc
      have hB : B.card = 2 := Finset.card_pair (Ne.symm (hne a))
      have hsum := Finset.card_sdiff_add_card_eq_card hb
      change T.card + B.card = s.card at hsum
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem pm_implies_tutte_ok : Specs.PerfectMatchingImpliesTutteBarrierWitnessSpec := by
  classical
  intro m adj hloop _ ⟨σ,hσ⟩ U k part _ hdisj hsep
  let O := Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)
  have hex (i : O) : ∃ x ∈ part (i : Fin k), σ x ∈ U := by
    by_contra! hn
    have hstay : ∀ x ∈ part (i : Fin k), σ x ∈ part (i : Fin k) := by
      intro x hx
      by_contra hx'
      have h := hsep (i : Fin k) x hx (σ x) (hn x hx) hx'
      simp [(hσ x).2] at h
    have hnf (x : Fin (2*m)) : σ x ≠ x := by
      intro eq
      have h := (hσ x).2
      rw [eq,hloop x] at h
      contradiction
    have he := even_card_of_involutive σ (fun x => (hσ x).1) hnf (part (i : Fin k)) hstay
    have ho := (Finset.mem_filter.mp i.property).2
    omega
  choose x hx hxU using hex
  let g : O → U := fun i => ⟨σ (x i),hxU i⟩
  have hg : Function.Injective g := by
    intro i j h
    have he : x i = x j := σ.injective (congrArg Subtype.val h)
    by_contra hij
    have hne : (i : Fin k) ≠ (j : Fin k) := fun eq => hij (Subtype.ext eq)
    exact Finset.disjoint_left.mp (hdisj _ _ hne) (hx i) (by rw [he]; exact hx j)
  change O.card ≤ U.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

#print axioms pm_implies_tutte_ok
end TutteOneFactorDag.PerfectMatchingImpliesTutteBarrierWitness
