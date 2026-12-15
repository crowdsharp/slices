import EmirpPrimesDag.Specs
import Mathlib.Data.Nat.Digits.Lemmas

namespace EmirpPrimesDag.LeadingOddCoprimeDigitEmirpWitness

theorem leading_1379_emirp_ok : Specs.LeadingOddCoprimeDigitEmirpWitnessSpec := by
  intro p hp₁₃ hp hrev
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlast : 1 ≤ p%10 := by omega
  have hlen : 1 ≤ (Nat.digits 10 (p/10)).length :=
    List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hpow : 10 ≤ 10^(Nat.digits 10 (p/10)).length := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 10) hlen
  have hbig : 10 ≤ Specs.rev10 p := by
    unfold Specs.rev10
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : p≠0),Nat.ofDigits_reverse_cons]
    exact (show 10*1 ≤ _ from Nat.mul_le_mul hpow hlast).trans (Nat.le_add_left _ _)
  have hrOdd := hrev.eq_two_or_odd.resolve_left (by omega)
  have hrfive : Specs.rev10 p % 5 ≠ 0 := by
    intro h
    exact (by omega : 5 ≠ Specs.rev10 p)
      ((Nat.dvd_prime_two_le hrev (by decide : 2 ≤ 5)).mp (Nat.dvd_of_mod_eq_zero h))
  omega

#print axioms leading_1379_emirp_ok
end EmirpPrimesDag.LeadingOddCoprimeDigitEmirpWitness
