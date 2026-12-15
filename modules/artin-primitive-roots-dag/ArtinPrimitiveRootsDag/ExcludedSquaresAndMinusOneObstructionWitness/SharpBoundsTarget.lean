import ArtinPrimitiveRootsDag.Specs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

namespace ArtinPrimitiveRootsDag.ExcludedSquaresAndMinusOneObstructionWitness

open Specs

theorem excluded_squares_artin_ok : ExcludedSquaresAndMinusOneObstructionWitnessSpec := by
  intro p hp h5
  have h1 : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · intro h
    apply h.2.2 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num, h1]
  · intro b h
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hodd := hp.odd_of_ne_two (by omega)
    let k := (p - 1) / 2
    have hk : 2 * k = p - 1 := by obtain ⟨a, ha⟩ := hodd; dsimp [k]; omega
    have hk' : k ∈ Finset.Icc 1 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnd : ¬ ((p : ℤ) ∣ b) := fun hd => h.2.1 (hd.trans (dvd_pow_self _ (by decide)))
    have hbar : (b : ZMod p) ≠ 0 := fun he => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp he)
    have hF : ((b ^ 2) ^ k : ℤ) ≡ 1 [ZMOD p] :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mp (by
        rw [Int.cast_pow, Int.cast_pow, ← pow_mul, hk, Int.cast_one]
        exact ZMod.pow_card_sub_one_eq_one hbar)
    apply h.2.2 k hk'
    exact (show ((b ^ 2) ^ k : ℤ) % p = (1 : ℤ) % p from hF).trans h1

#print axioms excluded_squares_artin_ok

end ArtinPrimitiveRootsDag.ExcludedSquaresAndMinusOneObstructionWitness
