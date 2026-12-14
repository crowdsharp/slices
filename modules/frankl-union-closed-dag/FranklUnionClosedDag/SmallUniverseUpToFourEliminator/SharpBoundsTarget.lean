import FranklUnionClosedDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace FranklUnionClosedDag.SmallUniverseUpToFourEliminator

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

private theorem singleton_doubleton_uc_ok : FranklUnionClosedDag.Specs.SingletonAndDoubletonEliminatorSpec := by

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

private theorem dense_average_card_uc_ok : FranklUnionClosedDag.Specs.DenseAverageCardEliminatorSpec := by

  intro n fam hn h
  let occurs (x : Fin n) := (fam.filter (fun a => x ∈ a)).card
  have hsub (a : Finset (Fin n)) : (Finset.univ.filter (fun x => x ∈ a)) = a := by
    ext x
    simp
  have hSum : (∑ x : Fin n, occurs x) = ∑ a ∈ fam, a.card := by
    calc
      _ = ∑ x : Fin n, ∑ a ∈ fam, if x ∈ a then 1 else 0 := by
        simp only [occurs, Finset.sum_boole, Nat.cast_id]
      _ = ∑ a ∈ fam, ∑ x : Fin n, if x ∈ a then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_boole, Nat.cast_id, hsub]
  by_contra hbad
  have hno (x : Fin n) : 2 * occurs x < fam.card :=
    Nat.lt_of_not_ge (fun hx => hbad ⟨x, hx⟩)
  have hlt : ∑ x : Fin n, 2 * occurs x < ∑ _x : Fin n, fam.card :=
    Finset.sum_lt_sum (fun x _ => (hno x).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hno _⟩
  rw [← Finset.mul_sum, hSum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hlt
  exact hlt.not_ge h
theorem small_universe_four_uc_ok : FranklUnionClosedDag.Specs.SmallUniverseUpToFourEliminatorSpec := by

  intro n F hn hF hc
  obtain ⟨s, hs, x, hx⟩ := hF
  by_cases hs2 : F.card ≤ 2
  · have hp : 0 < (F.filter fun a => x ∈ a).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs,hx⟩⟩
    exact ⟨x, by omega⟩
  by_cases hsmall : ∃ s ∈ F, s.Nonempty ∧ s.card ≤ 2
  · exact singleton_doubleton_uc_ok n F hc hsmall
  let nonemptySets := F.erase ∅
  have hbig (s) (hs : s ∈ nonemptySets) : 3 ≤ s.card := by
    have hNZ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
    by_contra! h
    exact hsmall ⟨s, (Finset.mem_erase.mp hs).2, hNZ, by omega⟩
  have hSum : 3 * nonemptySets.card ≤ ∑ s ∈ F, s.card := by
    have hp : (∑ _s ∈ nonemptySets, (3 : ℕ)) ≤ ∑ s ∈ nonemptySets, s.card :=
      Finset.sum_le_sum hbig
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm _ 3] at hp
    exact hp.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  have hErase : F.card ≤ nonemptySets.card + 1 := by
    by_cases h : ∅ ∈ F
    · have he : nonemptySets.card = F.card - 1 := Finset.card_erase_of_mem h
      omega
    · simp [nonemptySets, Finset.erase_eq_of_notMem h]
  apply dense_average_card_uc_ok n F (by have := x.isLt; omega)
  have hMul := Nat.mul_le_mul_right F.card hn
  omega


end FranklUnionClosedDag.SmallUniverseUpToFourEliminator
