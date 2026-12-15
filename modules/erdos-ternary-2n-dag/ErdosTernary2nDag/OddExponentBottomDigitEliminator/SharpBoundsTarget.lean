import ErdosTernary2nDag.Specs
import Mathlib.Algebra.Group.Nat.Defs

open scoped Classical

namespace ErdosTernary2nDag.OddExponentBottomDigitEliminator


theorem odd_exp_ternary_2n_ok : ErdosTernary2nDag.Specs.OddExponentBottomDigitEliminatorSpec := by
  intro n hn
  refine ⟨0, ?_⟩
  simp only [pow_zero, Nat.div_one]
  have h : 4 ^ (n / 2) % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  calc
    2 ^ n % 3 = (4 ^ (n / 2) * 2) % 3 := by
      congr 1
      have he : 2 * (n / 2) + 1 = n := by omega
      calc
        2 ^ n = 2 ^ (2 * (n / 2) + 1) := by rw [he]
        _ = 4 ^ (n / 2) * 2 := by rw [pow_add, pow_mul]; rfl
    _ = 2 := by rw [Nat.mul_mod, h]

end ErdosTernary2nDag.OddExponentBottomDigitEliminator
