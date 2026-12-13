import PalindromicPrimesDag.Specs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace PalindromicPrimesDag.EvenDigitPalindromeDivisibleByElevenWitness

private theorem reverseSum (L : List ℕ) :
    ((Nat.ofDigits 10 L : ℕ) : ZMod 11) +
      (-1 : ZMod 11) ^ L.length * ((Nat.ofDigits 10 L.reverse : ℕ) : ZMod 11) = 0 := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons x L ih =>
    simp only [Nat.ofDigits_cons, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
      List.length_cons, List.length_reverse, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ, mul_zero, add_zero]
    have hTen : ((10 : ℕ) : ZMod 11) = -1 := by decide
    rw [hTen]
    have hs : ((-1 : ZMod 11) ^ L.length * (-1 : ZMod 11) ^ L.length) = 1 := by
      rw [← mul_pow]
      simp
    linear_combination -ih - (x : ZMod 11) * hs

theorem even_pal_div11_ok : PalindromicPrimesDag.Specs.EvenDigitPalindromeDivisibleByElevenWitnessSpec := by
  intro p hp hprime hpal
  by_contra hodd
  let L := Nat.digits 10 p
  have hlen : L.length = 2 * (L.length / 2) := by
    change L.length % 2 ≠ 1 at hodd
    omega
  have hsign : (-1 : ZMod 11) ^ L.length = 1 := by
    have h2 : (-1 : ZMod 11)^2 = 1 := by decide
    rw [hlen, pow_mul, h2, one_pow]
  have hrev : L.reverse = L := hpal
  have he := reverseSum L
  rw [hrev, hsign, one_mul, ← two_mul] at he
  have hz : ((Nat.ofDigits 10 L : ℕ) : ZMod 11) = 0 := by
    have hl : (6 : ZMod 11) * 2 = 1 := by decide
    have h := congrArg (fun z : ZMod 11 => 6 * z) he
    rwa [← mul_assoc, hl, one_mul, mul_zero] at h
  have hd : 11 ∣ p := (ZMod.natCast_eq_zero_iff p 11).mp (by
    simpa only [L, Nat.ofDigits_digits] using hz)
  rcases hprime.eq_one_or_self_of_dvd 11 hd with hn | hn <;> omega

end PalindromicPrimesDag.EvenDigitPalindromeDivisibleByElevenWitness
