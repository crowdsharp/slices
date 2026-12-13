import FermatNumbersSquarefreeDag.Specs
import Mathlib.Data.ZMod.Basic

open scoped Classical

namespace FermatNumbersSquarefreeDag.SquareFactorImpliesWieferichWitness


theorem square_factor_wieferich_ok : FermatNumbersSquarefreeDag.Specs.SquareFactorImpliesWieferichWitnessSpec := by
  intro order m p hp hsq
  have hd : p ∣ (2^(2^m)+1) := (show p ∣ p^2 from ⟨p, by rw [Nat.pow_two]⟩).trans hsq
  obtain ⟨_, ho⟩ := order m p hp hd
  obtain ⟨k, hk⟩ := ho
  have hcast : (2 : ZMod (p^2))^(2^m : ℕ) + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (2^(2^m)+1) (p^2)).mpr hsq
    push_cast at hc
    exact hc
  have hneg : (2 : ZMod (p^2))^(2^m : ℕ) = -1 := by
    calc
      _ = ((2 : ZMod (p^2))^(2^m : ℕ) + 1) - 1 := (add_sub_cancel_right _ _).symm
      _ = -1 := by rw [hcast, zero_sub]
  have hone : (2 : ZMod (p^2))^(p-1) = 1 := by
    have hdouble : (2:ℕ)^(m+1) = 2^m*2 := Nat.pow_succ _ _
    rw [hk, hdouble, pow_mul, pow_mul, hneg]
    simp
  apply (ZMod.natCast_eq_zero_iff (2^(p-1)-1) (p^2)).mp
  rw [Nat.cast_sub (Nat.pow_pos (by decide : 0 < 2)), Nat.cast_pow, Nat.cast_one]
  change (2 : ZMod (p^2))^(p-1) - 1 = 0
  rw [hone, sub_self]

end FermatNumbersSquarefreeDag.SquareFactorImpliesWieferichWitness
