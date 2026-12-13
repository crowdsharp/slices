import ErdosFaberLovaszDag.Specs
import Mathlib.Data.Fintype.EquivFin

namespace ErdosFaberLovaszDag.CommonHubSunflowerEliminator

open ErdosFaberLovaszDag.Specs

theorem common_hub_sunflower_efl_ok : CommonHubSunflowerEliminatorSpec := by
  classical
  intro n m A hub hn hFamily hHub
  let petal (i : Fin n) := (A i).erase hub
  let e (i : Fin n) : ↥(petal i) ≃ Fin (n - 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (hHub i), hFamily.1 i])
  let localColor (i : Fin n) (v : ↥(petal i)) : Fin n :=
    ⟨(e i v).val + 1, by have := (e i v).isLt; omega⟩
  let color (v : Fin m) : Fin n :=
    if h : ∃ i, v ∈ petal i then localColor h.choose ⟨v, h.choose_spec⟩ else ⟨0, hn⟩
  have colorHub : (color hub).val = 0 := by
    have hh : ¬ ∃ i, hub ∈ petal i := by simp [petal]
    simp only [color, dite_eq_right hh]
  have onPetal (i : Fin n) (v : Fin m) (hv : v ∈ petal i) :
      color v = localColor i ⟨v, hv⟩ := by
    have hex : ∃ j, v ∈ petal j := ⟨i, hv⟩
    have hi : hex.choose = i := by
      by_contra hne
      have hv' := Finset.mem_erase.mp hv
      have hw' := Finset.mem_erase.mp hex.choose_spec
      have hle := hFamily.2 hex.choose i hne
      exact hv'.1 (Finset.card_le_one.mp hle v (Finset.mem_inter.mpr ⟨hw'.2, hv'.2⟩)
        hub (Finset.mem_inter.mpr ⟨hHub hex.choose, hHub i⟩))
    simp only [color, dite_eq_left hex]
    have same : (⟨hex.choose, hex.choose_spec⟩ : {j : Fin n // v ∈ petal j}) = ⟨i, hv⟩ :=
      Subtype.ext hi
    exact congrArg (fun j : {j : Fin n // v ∈ petal j} => localColor j.val ⟨v, j.property⟩)
      same
  refine ⟨color, ?_⟩
  intro i u v hu hv huv heq
  by_cases h₁ : u = hub
  · subst u
    have hvp : v ∈ petal i := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have he := congrArg Fin.val (heq.trans (onPetal i v hvp))
    rw [colorHub] at he
    change 0 = (e i ⟨v, hvp⟩).val + 1 at he
    omega
  by_cases h₂ : v = hub
  · subst v
    have hup : u ∈ petal i := Finset.mem_erase.mpr ⟨h₁, hu⟩
    have he := congrArg Fin.val (heq.symm.trans (onPetal i u hup))
    rw [colorHub] at he
    change 0 = (e i ⟨u, hup⟩).val + 1 at he
    omega
  have hup : u ∈ petal i := Finset.mem_erase.mpr ⟨h₁, hu⟩
  have hvp : v ∈ petal i := Finset.mem_erase.mpr ⟨h₂, hv⟩
  rw [onPetal i u hup, onPetal i v hvp] at heq
  have he := congrArg Fin.val heq
  change (e i ⟨u, hup⟩).val + 1 = (e i ⟨v, hvp⟩).val + 1 at he
  have same : e i ⟨u, hup⟩ = e i ⟨v, hvp⟩ := Fin.ext (Nat.add_right_cancel he)
  exact huv (congrArg Subtype.val ((e i).injective same))

#print axioms common_hub_sunflower_efl_ok

end ErdosFaberLovaszDag.CommonHubSunflowerEliminator
