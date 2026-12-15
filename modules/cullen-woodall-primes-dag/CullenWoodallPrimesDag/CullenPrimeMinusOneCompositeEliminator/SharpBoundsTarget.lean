import CullenWoodallPrimesDag.Specs
import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace CullenWoodallPrimesDag.CullenPrimeMinusOneCompositeEliminator


theorem cullen_prime_minus_one_ok : CullenWoodallPrimesDag.Specs.CullenPrimeMinusOneCompositeEliminatorSpec := by
  intro p hp h5
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hf := ZMod.pow_card_sub_one_eq_one ht
  have hdiv : p ∣ ((p-1)*2^(p-1)+1) := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    rw [hf, mul_one, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub, neg_add_cancel]
  refine ⟨hdiv, ?_⟩
  intro hprime
  have h2 : 2 ≤ 2^(p-1) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ p-1 by omega)
  have hs : (p-1)*2 ≤ (p-1)*2^(p-1) := Nat.mul_le_mul_left _ h2
  have he := hprime.eq_one_or_self_of_dvd p hdiv
  omega

end CullenWoodallPrimesDag.CullenPrimeMinusOneCompositeEliminator
