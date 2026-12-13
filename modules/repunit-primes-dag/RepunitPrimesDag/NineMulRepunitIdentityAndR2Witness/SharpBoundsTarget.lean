import RepunitPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace RepunitPrimesDag.NineMulRepunitIdentityAndR2Witness


theorem nine_mul_repunit_r2_ok : RepunitPrimesDag.Specs.NineMulRepunitIdentityAndR2WitnessSpec := by
  constructor
  · intro n
    have hm : ∀ j : ℕ, 10 ^ j % 9 = 1 := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ, Nat.mul_mod, ih]
    have hdiv : 9 ∣ 10 ^ n - 1 := by
      refine ⟨10 ^ n / 9, ?_⟩
      have hsplit := Nat.mod_add_div (10 ^ n) 9
      rw [hm n] at hsplit
      omega
    have hpos : 0 < (10 : ℕ) ^ n := Nat.pow_pos (by decide)
    change 9 * ((10 ^ n - 1) / 9) + 1 = 10 ^ n
    rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel hpos]
  · change Nat.Prime 11
    norm_num

end RepunitPrimesDag.NineMulRepunitIdentityAndR2Witness
