import BealFermatCatalanDag.Specs
import Mathlib.NumberTheory.FLT.Four

open scoped Classical

namespace BealFermatCatalanDag.QuarticQuarticEvenExponentEliminator


theorem quartic_even_beal_ok : BealFermatCatalanDag.Specs.QuarticQuarticEvenExponentEliminatorSpec := by
  intro A B C x y z hA hB hC hx hy hz hxd hyd hzd he
  obtain ⟨a, ha⟩ := hxd
  obtain ⟨b, hb⟩ := hyd
  obtain ⟨c, hc⟩ := hzd
  have hA' : ((A : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show A ≠ 0 by omega))
  have hB' : ((B : ℤ) ^ b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show B ≠ 0 by omega))
  apply not_fermat_42 hA' hB' (c := (C : ℤ) ^ c)
  rw [ha, hb, hc, Nat.mul_comm 4 a, Nat.mul_comm 4 b, Nat.mul_comm 2 c,
    pow_mul, pow_mul, pow_mul] at he
  exact_mod_cast he

end BealFermatCatalanDag.QuarticQuarticEvenExponentEliminator
