import ArtinPrimitiveRootsDag.Specs
import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace ArtinPrimitiveRootsDag.SafePrimeThreeCheckAdapter


theorem safe_prime_artin_check_ok : ArtinPrimitiveRootsDag.Specs.SafePrimeThreeCheckAdapterSpec := by
  intro q a hq hq₂ hp ha hd h1 h2 hQ
  let p := 2 * q + 1
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let x : ZMod p := a
  have hnz : x ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hp₁ : 1 < p := by dsimp [p]; omega
  have hone : (1 : ℤ) % (p : ℤ) = 1 :=
    Int.emod_eq_of_lt (by decide) (by exact_mod_cast hp₁)
  have hpow (k : ℕ) : x ^ k = 1 ↔ (a ^ k) % (p : ℤ) = 1 := by
    simpa only [Int.cast_pow, Int.cast_one, hone] using (ZMod.intCast_eq_intCast_iff' (a ^ k) 1 p)
  have hdvd : orderOf x ∣ 2 * q := by
    simpa only [p, Nat.add_sub_cancel] using ZMod.orderOf_dvd_card_sub_one hnz
  have hxord := pow_orderOf_eq_one x
  obtain ⟨d, e, hd₂, heQ, hord⟩ := dvd_mul.mp hdvd
  have hord' : orderOf x = 2 * q := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd₂ with hd₁ | hd₂ <;>
      rcases (Nat.dvd_prime hq).mp heQ with he₁ | he₂
    · have h : x ^ 1 = 1 := by simpa only [hord, hd₁, he₁, one_mul] using hxord
      exact (h1 (by simpa only [pow_one] using (hpow 1).mp h)).elim
    · have h : x ^ q = 1 := by simpa only [hord, hd₁, he₂, one_mul] using hxord
      exact (hQ ((hpow q).mp h)).elim
    · have h : x ^ 2 = 1 := by simpa only [hord, hd₂, he₁, mul_one] using hxord
      exact (h2 ((hpow 2).mp h)).elim
    · simpa only [hd₂, he₂] using hord
  refine ⟨hp, hd, ?_⟩
  intro k hk h
  have hkd := orderOf_dvd_of_pow_eq_one ((hpow k).mpr h)
  rw [hord'] at hkd
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  have hle := Nat.le_of_dvd (by omega : 0 < k) hkd
  omega

end ArtinPrimitiveRootsDag.SafePrimeThreeCheckAdapter
