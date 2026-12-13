import ArrowImpossibilityDag.Specs
import Mathlib.Logic.Equiv.Basic

open scoped Classical

namespace ArrowImpossibilityDag.ThreeAlternativesProfileExtensionAdapter


theorem three_alt_profile_ext_ok : ArrowImpossibilityDag.Specs.ThreeAlternativesProfileExtensionAdapterSpec := by
  intro m a b c hm hab hbc hac
  let first : Fin m := ⟨0, by omega⟩
  let second : Fin m := ⟨1, by omega⟩
  let third : Fin m := ⟨2, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have h12 : first < second := by change (0 : ℕ) < 1; decide
  have h23 : second < third := by change (1 : ℕ) < 2; decide
  have h13 : first < third := h12.trans h23
  let p := Equiv.swap a first
  have pa : p a = first := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p b) second)
  have qa : q a = first := by
    change Equiv.swap (p b) second (p a) = first
    rw [pa]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hab (p.injective (pa.trans h))) h12.ne
  have qb : q b = second := Equiv.swap_apply_left _ _
  let r := q.trans (Equiv.swap (q c) third)
  have ra : r a = first := by
    change Equiv.swap (q c) third (q a) = first
    rw [qa]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hac (q.injective (qa.trans h))) h13.ne
  have rb : r b = second := by
    change Equiv.swap (q c) third (q b) = second
    rw [qb]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hbc (q.injective (qb.trans h))) h23.ne
  have rc : r c = third := Equiv.swap_apply_left _ _
  let rbot := Equiv.swap b last
  let rtop := Equiv.swap b first
  refine ⟨⟨r, r.bijective, ?_⟩, ⟨rbot, rbot.bijective, ?_⟩,
    ⟨rtop, rtop.bijective, ?_⟩⟩
  · rw [ra, rb, rc]
    exact ⟨h12, h23⟩
  · intro x hx
    have hb : rbot b = last := Equiv.swap_apply_left _ _
    have hn : rbot x ≠ last := fun h => hx (rbot.injective (h.trans hb.symm))
    rw [hb]
    apply lt_of_le_of_ne _ hn
    have hval := (rbot x).isLt
    change (rbot x).val ≤ m - 1
    omega
  · intro x hx
    have hb : rtop b = first := Equiv.swap_apply_left _ _
    have hn : first ≠ rtop x := fun h => hx (rtop.injective (h.symm.trans hb.symm))
    rw [hb]
    exact lt_of_le_of_ne (Nat.zero_le _) hn

end ArrowImpossibilityDag.ThreeAlternativesProfileExtensionAdapter
