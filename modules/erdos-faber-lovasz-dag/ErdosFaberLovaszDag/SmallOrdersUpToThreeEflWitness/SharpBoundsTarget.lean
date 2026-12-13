import ErdosFaberLovaszDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

namespace ErdosFaberLovaszDag.SmallOrdersUpToThreeEflWitness

open ErdosFaberLovaszDag.Specs

private theorem color_of_few_shared {n m : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 1 ≤ n) (hsize : ∀ i, (A i).card = n) (S : Finset (Fin m))
    (hS : S.card ≤ n) (shared : ∀ i j, i ≠ j → A i ∩ A j ⊆ S) :
    HasEflColoring n m A := by
  classical
  let reservedColor (v : ↥S) : Fin n := Fin.castLE hS (S.equivFin v)
  have reservedInj : Function.Injective reservedColor :=
    Fin.castLE_injective hS |>.comp S.equivFin.injective
  let used (i : Fin n) := (A i ∩ S).attach.image
    (fun v => reservedColor ⟨v.val, (Finset.mem_inter.mp v.property).2⟩)
  let rest (i : Fin n) := Finset.univ \ used i
  have hUsed (i : Fin n) : (used i).card = (A i ∩ S).card := by
    unfold used
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (congrArg (fun v : ↥S => v.val) (reservedInj hab))
  have hRest (i : Fin n) : (A i \ S).card = (rest i).card := by
    unfold rest
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hUsed]
    have he := Finset.card_sdiff_add_card_inter (A i) S
    rw [hsize] at he
    omega
  let e (i : Fin n) : ↥(A i \ S) ≃ ↥(rest i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hRest i)
  let color (v : Fin m) : Fin n :=
    if h : v ∈ S then reservedColor ⟨v, h⟩
    else if h' : ∃ i, v ∈ A i \ S then (e h'.choose ⟨v, h'.choose_spec⟩).val else ⟨0, hn⟩
  have localColor (i : Fin n) (v : Fin m) (hv : v ∈ A i) (hs : v ∉ S) :
      color v = (e i ⟨v, Finset.mem_sdiff.mpr ⟨hv, hs⟩⟩).val := by
    have hex : ∃ j, v ∈ A j \ S := ⟨i, Finset.mem_sdiff.mpr ⟨hv, hs⟩⟩
    have hi : hex.choose = i := by
      by_contra hne
      exact hs (shared _ _ hne (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hex.choose_spec).1, hv⟩))
    let f (j : {j : Fin n // v ∈ A j \ S}) : Fin n := (e j.val ⟨v, j.property⟩).val
    have same : (⟨hex.choose, hex.choose_spec⟩ : {j : Fin n // v ∈ A j \ S}) =
        ⟨i, Finset.mem_sdiff.mpr ⟨hv, hs⟩⟩ := Subtype.ext hi
    simpa only [color, dite_eq_right hs, dite_eq_left hex] using congrArg f same
  have used_if_shared (i : Fin n) (v : Fin m) (hv : v ∈ A i) (hs : v ∈ S) :
      color v ∈ used i := by
    simp only [color, dite_eq_left hs]
    exact Finset.mem_image.mpr
      ⟨⟨v, Finset.mem_inter.mpr ⟨hv, hs⟩⟩, Finset.mem_attach _ _, rfl⟩
  have unused_if_private (i : Fin n) (v : Fin m) (hv : v ∈ A i) (hs : v ∉ S) :
      color v ∉ used i := by
    rw [localColor i v hv hs]
    exact (Finset.mem_sdiff.mp (e i ⟨v, Finset.mem_sdiff.mpr ⟨hv, hs⟩⟩).property).2
  refine ⟨color, ?_⟩
  intro i u v hu hv huv heq
  by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
  · simp only [color, dite_eq_left huS, dite_eq_left hvS] at heq
    exact huv (congrArg Subtype.val (reservedInj heq))
  · exact unused_if_private i v hv hvS (heq ▸ used_if_shared i u hu huS)
  · exact unused_if_private i u hu huS (heq.symm ▸ used_if_shared i v hv hvS)
  · rw [localColor i u hu huS, localColor i v hv hvS] at heq
    exact huv (congrArg Subtype.val ((e i).injective (Subtype.ext heq)))

theorem small_orders_three_efl_ok : SmallOrdersUpToThreeEflWitnessSpec := by
  classical
  intro n m A hn hsmall hFamily
  let sharedVertex (v : Fin m) := ∃ i j, i < j ∧ v ∈ A i ∩ A j
  let S : Finset (Fin m) := Finset.univ.filter sharedVertex
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hPairs : pairs.card ≤ n := by
    dsimp only [pairs]
    interval_cases n <;> decide
  have hShared (v : ↥S) : sharedVertex v.val := (Finset.mem_filter.mp v.property).2
  choose i j hlt hmem using hShared
  have hCount : S.card ≤ pairs.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe pairs]
    apply Fintype.card_le_of_injective (fun v : ↥S =>
      (⟨(i v, j v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt v⟩⟩ : ↥pairs))
    intro u v h
    have h1 := congrArg (fun p : ↥pairs => p.val.1) h
    have h2 := congrArg (fun p : ↥pairs => p.val.2) h
    have hv : v.val ∈ A (i u) ∩ A (j u) := by
      change i u = i v at h1
      change j u = j v at h2
      rw [h1, h2]
      exact hmem v
    exact Subtype.ext (Finset.card_le_one.mp
      (hFamily.2 _ _ (hlt u).ne) u.val (hmem u) v.val hv)
  refine color_of_few_shared A hn hFamily.1 S (hCount.trans hPairs) ?_
  intro i j hij v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hv⟩
  · exact ⟨j, i, h, by simpa only [Finset.inter_comm] using hv⟩

#print axioms small_orders_three_efl_ok

end ErdosFaberLovaszDag.SmallOrdersUpToThreeEflWitness
