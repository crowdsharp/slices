import FranklUnionClosedDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace FranklUnionClosedDag.SingletonAndDoubletonEliminator


private lemma adjoining_injective_on_avoiding {n : ℕ}
    (s : Finset (Fin n)) : Set.InjOn (fun a : Finset (Fin n) => a ∪ s) {a | Disjoint a s} := by
  intro a ha b hb h
  ext x
  change Disjoint a s at ha
  change Disjoint b s at hb
  have ha' := Finset.disjoint_left.mp ha
  have hb' := Finset.disjoint_left.mp hb
  have hmem := congrArg (fun t : Finset (Fin n) => x ∈ t) h
  simp only [Finset.mem_union] at hmem
  by_cases hx : x ∈ s
  · exact iff_of_false (fun h => ha' h hx) (fun h => hb' h hx)
  · simpa [hx] using hmem

private lemma avoiding_card_le_containing {n : ℕ} (F : Finset (Finset (Fin n)))
    (hc : Specs.IsUnionClosed F) (s : Finset (Fin n)) (hs : s ∈ F) :
    (F.filter (fun a => Disjoint a s)).card ≤ (F.filter (fun a => s ⊆ a)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun a => a ∪ s)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨hc a (Finset.mem_filter.mp ha).1 s hs,
      fun _ hb => Finset.mem_union.mpr (Or.inr hb)⟩
  · intro a ha b hb he
    exact adjoining_injective_on_avoiding s
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he

theorem singleton_doubleton_uc_ok : FranklUnionClosedDag.Specs.SingletonAndDoubletonEliminatorSpec := by

  intro n F hc hsmall
  obtain ⟨s, hs, hne, hsz⟩ := hsmall
  have hc1 : 1 ≤ s.card := Finset.card_pos.mpr hne
  have hBound := avoiding_card_le_containing F hc s hs
  by_cases h1 : s.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have ha : (F.filter (fun a => Disjoint a {x})).card =
        (F.filter (fun a => x ∉ a)).card := by
      exact congrArg Finset.card (Finset.ext fun a => by simp)
    have hb : (F.filter (fun a => {x} ⊆ a)).card =
        (F.filter (fun a => x ∈ a)).card := by
      simp
    rw [ha, hb] at hBound
    have hTotal := Finset.card_filter_add_card_filter_not (s := F) (p := fun a => x ∈ a)
    exact ⟨x, by omega⟩
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
    let F₀ := F.filter (fun a => Disjoint a {x,y})
    let F₂ := F.filter (fun a => {x,y} ⊆ a)
    let Fx := F.filter (fun a => x ∈ a)
    let Fy := F.filter (fun a => y ∈ a)
    have hEq : Fx.card + Fy.card + F₀.card = F.card + F₂.card := by
      calc
        _ = ∑ a ∈ F, ((if x ∈ a then 1 else 0) + (if y ∈ a then 1 else 0) +
            (if Disjoint a {x,y} then 1 else 0)) := by
          simp only [Fx,Fy,F₀,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id]
        _ = ∑ a ∈ F, (1 + (if {x,y} ⊆ a then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases hx : x ∈ a <;> by_cases hy : y ∈ a <;> simp [Finset.insert_subset_iff,hx,hy]
        _ = _ := by simp [F₂,Finset.sum_add_distrib]
    have hLe : F₀.card ≤ F₂.card := hBound
    by_cases hx : F.card ≤ 2*Fx.card
    · exact ⟨x,hx⟩
    · refine ⟨y, ?_⟩
      change F.card ≤ 2*Fy.card
      omega


end FranklUnionClosedDag.SingletonAndDoubletonEliminator
