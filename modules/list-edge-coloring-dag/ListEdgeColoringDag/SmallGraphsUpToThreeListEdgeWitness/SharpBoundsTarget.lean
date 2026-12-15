import ListEdgeColoringDag.Specs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod

namespace ListEdgeColoringDag.SmallGraphsUpToThreeListEdgeWitness

open Specs

theorem small_graphs_three_list_edge_ok : SmallGraphsUpToThreeListEdgeWitnessSpec := by
  classical
  intro n K adj L hn hloop hsym ⟨orig, ho, hp⟩ hcap
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ adj p.1 p.2 = true)
  have hmem (a b : Fin n) : (a,b) ∈ E ↔ a < b ∧ adj a b = true := by simp [E]
  have hshare (a b c d : Fin n) (hab : a < b) (hcd : c < d) :
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra! h
    have h1 : a.val ≠ c.val := fun he => h.1 (Fin.ext he)
    have h2 : a.val ≠ d.val := fun he => h.2.1 (Fin.ext he)
    have h3 : b.val ≠ c.val := fun he => h.2.2.1 (Fin.ext he)
    have h4 : b.val ≠ d.val := fun he => h.2.2.2 (Fin.ext he)
    have hab' : a.val < b.val := hab
    have hcd' : c.val < d.val := hcd
    omega
  let ci (e : E) : Fin K :=
    ⟨orig e.val.1 e.val.2, (ho _ _ ((hmem _ _).mp e.property).2).2⟩
  have hci : Function.Injective ci := by
    intro e f hef
    obtain ⟨⟨a,b⟩, he⟩ := e
    obtain ⟨⟨c,d⟩, hf⟩ := f
    obtain ⟨hab, ea⟩ := (hmem a b).mp he
    obtain ⟨hcd, ec⟩ := (hmem c d).mp hf
    have hcolor : orig a b = orig c d := congrArg Fin.val hef
    have ea' : adj b a = true := by rw [(hsym b a).1, ea]
    have ec' : adj d c = true := by rw [(hsym d c).1, ec]
    rcases hshare a b c d hab hcd with h | h | h | h
    · subst c
      have heq : b = d := by
        by_contra h
        exact hp a b d ea ec h hcolor
      subst d
      rfl
    · subst d
      exact False.elim (hp a b c ea ec' (by omega)
        (hcolor.trans (ho c a ec).1))
    · subst c
      exact False.elim (hp b a d ea' ec (by omega)
        ((ho a b ea).1.symm.trans hcolor))
    · subst d
      have heq : a = c := by
        by_contra h
        exact hp b a c ea' ec' h ((ho a b ea).1.symm.trans
          (hcolor.trans (ho c b ec).1))
      subst c
      rfl
  let lists (e : E) := L e.val.1 e.val.2
  have hcard : Fintype.card E ≤ K := by simpa using Fintype.card_le_of_injective ci hci
  obtain ⟨f, hf, hL⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' lists).mp (by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨e, he⟩ := hs
      have hcap' : K ≤ (lists e).card := hcap _ _ ((hmem _ _).mp e.property).2
      exact ((Finset.card_le_univ s).trans (hcard.trans hcap')).trans
        (Finset.card_le_card (fun _ h => Finset.mem_biUnion.mpr ⟨e, he, h⟩))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp)
  let norm (a b : Fin n) := (min a b, max a b)
  have hnE (a b : Fin n) (hab : adj a b = true) : norm a b ∈ E := by
    have hne : a ≠ b := by rintro rfl; simp [hloop a] at hab
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [norm, min_eq_left h.le, max_eq_right h.le, hmem] using ⟨h, hab⟩
    · have ha : adj b a = true := by rwa [(hsym b a).1]
      simpa only [norm, min_eq_right h.le, max_eq_left h.le, hmem] using ⟨h, ha⟩
  let use (e : Fin n × Fin n) : ℕ := if h : e ∈ E then f ⟨e, h⟩ else 0
  refine ⟨fun a b => use (norm a b), ?_, ?_⟩
  · intro a b hab
    refine ⟨congrArg use (Prod.ext (min_comm _ _) (max_comm _ _)), ?_⟩
    simp only [use, dite_eq_left (hnE a b hab)]
    have hl := hL ⟨norm a b, hnE a b hab⟩
    rcases le_total a b with h | h
    · simpa [lists, norm, min_eq_left h, max_eq_right h] using hl
    · simpa [lists, norm, min_eq_right h, max_eq_left h, (hsym b a).2] using hl
  · intro a b c hab hac hbc hb
    have h : norm a b = norm a c := by
      have he : (⟨norm a b, hnE a b hab⟩ : E) = ⟨norm a c, hnE a c hac⟩ := hf (by
        simpa only [use, dite_eq_left (hnE a b hab), dite_eq_left (hnE a c hac)] using hb)
      exact congrArg Subtype.val he
    have hm := congrArg Prod.fst h
    have hx := congrArg Prod.snd h
    dsimp [norm] at hm hx
    apply hbc
    rcases le_total a b with hb | hb <;> rcases le_total a c with hc | hc
    · simpa [max_eq_right hb, max_eq_right hc] using hx
    · rw [max_eq_right hb, max_eq_left hc] at hx
      rw [min_eq_left hb, min_eq_right hc] at hm
      exact hx.trans hm
    · rw [max_eq_left hb, max_eq_right hc] at hx
      rw [min_eq_right hb, min_eq_left hc] at hm
      exact hm.trans hx
    · simpa [min_eq_right hb, min_eq_right hc] using hm

#print axioms small_graphs_three_list_edge_ok

end ListEdgeColoringDag.SmallGraphsUpToThreeListEdgeWitness
