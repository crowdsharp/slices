import CapSetBaseDag.Specs
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CapSetBaseDag.BinaryCubeTwoPowLowerCapSetWitness


theorem binary_cube_cap_set_ok : CapSetBaseDag.Specs.BinaryCubeTwoPowLowerCapSetWitnessSpec := by
  classical
  intro n _
  let e (f : Fin n → Fin 2) (i : Fin n) : Fin 3 := ⟨(f i).val, (f i).isLt.trans (by decide)⟩
  let A := (Finset.univ : Finset (Fin n → Fin 2)).image e
  have eInj : Function.Injective e := by
    intro f g h
    funext i
    exact Fin.ext (congrArg (fun q : Fin n → Fin 3 => (q i).val) h)
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy z hz hsum
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
    have coord (i : Fin n) : a i = b i ∧ b i = c i := by
      have hval := congrArg Fin.val (hsum i)
      simp only [Fin.val_add, Fin.val_zero, e] at hval
      have ha := (a i).isLt
      have hb := (b i).isLt
      have hc := (c i).isLt
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    exact ⟨congrArg e (funext fun i => (coord i).1), congrArg e (funext fun i => (coord i).2)⟩
  · simp [A, Finset.card_image_of_injective _ eInj, Fintype.card_pi_const]

end CapSetBaseDag.BinaryCubeTwoPowLowerCapSetWitness
