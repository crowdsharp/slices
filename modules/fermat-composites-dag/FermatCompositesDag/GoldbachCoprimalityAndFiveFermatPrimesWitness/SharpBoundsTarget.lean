import FermatCompositesDag.Specs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace FermatCompositesDag.GoldbachCoprimalityAndFiveFermatPrimesWitness


theorem goldbach_coprime_f0_f4_ok : FermatCompositesDag.Specs.GoldbachCoprimalityAndFiveFermatPrimesWitnessSpec := by
  constructor
  · intro n hn
    interval_cases n <;> norm_num [Specs.fermatNum]
  · intro m n hmn
    let f := Specs.fermatNum m
    have hp (a : ℕ) : 0 < 2^(2^a) := Nat.two_pow_pos _
    have hn : 2 ≤ Specs.fermatNum n := by have h := hp n; unfold Specs.fermatNum; omega
    have hdiff : f ∣ Specs.fermatNum n - 2 := by
      have h₀ : (2 ^ (2 ^ m) : ZMod f) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        have hff : (f : ZMod f) = 0 := ZMod.natCast_self f
        change ((2 ^ (2 ^ m) + 1 : ℕ) : ZMod f) = 0 at hff
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hff
      have hexp : 2 ^ m * 2 ^ (n-m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn.le]
      have he : Even (2^(n-m)) := by
        obtain ⟨r, hr⟩ : ∃ r : ℕ, n-m = r+1 := ⟨n-m-1, by omega⟩
        rw [hr, pow_succ]
        exact ⟨2^r, by omega⟩
      have h₁ : (2 ^ (2 ^ n) : ZMod f) = 1 := by
        rw [← hexp, pow_mul, h₀, he.neg_pow, one_pow]
      apply (ZMod.natCast_eq_zero_iff _ f).mp
      rw [Nat.cast_sub hn]
      simp only [Specs.fermatNum, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [h₁, one_add_one_eq_two, sub_self]
    refine ⟨hdiff, Nat.coprime_of_dvd ?_⟩
    intro p hprime hpm hpn
    have hd : p ∣ 2 := by
      have hd' := Nat.dvd_sub hpn (hpm.trans hdiff)
      rwa [show Specs.fermatNum n - (Specs.fermatNum n - 2) = 2 by omega] at hd'
    have hpt := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hd
    subst p
    have hmEven : 2 ∣ 2^(2^m) := dvd_pow_self _ (by have := Nat.two_pow_pos m; omega)
    unfold Specs.fermatNum at hpm
    omega

end FermatCompositesDag.GoldbachCoprimalityAndFiveFermatPrimesWitness
