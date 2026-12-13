import Superpermutation872Dag.Specs
import Mathlib.Data.Fintype.Perm

open scoped Classical

namespace Superpermutation872Dag.FactorialPlusNMinusOneWindowFloorWitness

open Superpermutation872Dag.Specs

theorem fact_window_floor_superperm_ok : Superpermutation872Dag.Specs.FactorialPlusNMinusOneWindowFloorWitnessSpec := by
  intro n L w hn hw
  classical
  choose pos hpos hword using hw
  have hL : n ≤ L := by have := hpos (Equiv.refl (Fin n)); omega
  let f (π : Equiv.Perm (Fin n)) : Fin (L + 1 - n) := ⟨pos π, by have := hpos π; omega⟩
  have hinj : Function.Injective f := by
    intro π σ he
    have heq : pos π = pos σ := congrArg Fin.val he
    apply Equiv.ext
    intro j
    have hij : pos π + j.val < L := by have := hpos π; have := j.isLt; omega
    let idx : Fin L := ⟨pos π + j.val, hij⟩
    exact (hword π j idx rfl).symm.trans (hword σ j idx (by simp [idx, heq]))
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_perm, Fintype.card_fin] at hc
  omega

end Superpermutation872Dag.FactorialPlusNMinusOneWindowFloorWitness
