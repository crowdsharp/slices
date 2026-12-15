import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- @donor: wagstaff-prime-divisor-order | Prime divisors of a Wagstaff number have multiplicative order twice the prime exponent. -/
theorem crowdSharpWagstaffDivisor (p q : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hdiv : q ∣ (2 ^ p + 1) / 3) : 2 * p ∣ q - 1 := by
  have hpodd := hp.odd_of_ne_two (by omega)
  have signed {m : ℕ} (hm : m ∣ 2 ^ p + 1) : (2 : ZMod m) ^ p = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hm
    have hsum : (2 : ZMod m) ^ p + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hz
    exact eq_neg_of_add_eq_zero_left hsum
  have hthree : 3 ∣ 2 ^ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have htwo : (2 : ZMod 3) = -1 := by decide
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      htwo, hpodd.neg_one_pow, neg_add_cancel]
  have hmul := Nat.div_mul_cancel hthree
  have hq3 : q ≠ 3 := by
    intro heq
    subst q
    obtain ⟨k, hk⟩ := hdiv
    have hnine : 9 ∣ 2 ^ p + 1 := by
      refine ⟨k, ?_⟩
      rw [hk] at hmul
      omega
    have hpn3 : p % 3 ≠ 0 := by
      intro h
      have hd := Nat.dvd_of_mod_eq_zero h
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have hpn2 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hrem : p % 6 = 1 ∨ p % 6 = 5 := by omega
    have hcycle : (2 : ZMod 9) ^ (6 : ℕ) = 1 := by decide
    have hreduced : (2 : ZMod 9) ^ p = (2 : ZMod 9) ^ (p % 6) := calc
      _ = (2 : ZMod 9) ^ (6 * (p / 6) + p % 6) := congrArg _ (by omega)
      _ = _ := by rw [pow_add, pow_mul, hcycle, one_pow, one_mul]
    rcases hrem with h | h
    · have hbad : (2 : ZMod 9) ^ (1 : ℕ) ≠ -1 := by decide
      exact hbad (by simpa only [h] using hreduced.symm.trans (signed hnine))
    · have hbad : (2 : ZMod 9) ^ (5 : ℕ) ≠ -1 := by decide
      exact hbad (by simpa only [h] using hreduced.symm.trans (signed hnine))
  have hz : (2 : ZMod q) ^ p = -1 := signed (hmul ▸ dvd_mul_of_dvd_left hdiv 3)
  letI : Fact q.Prime := ⟨hq⟩
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by omega : p ≠ 0)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have hq2 : q ≠ 2 := by
    intro heq
    subst q
    exact hnz (by rfl)
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    rcases ZMod.neg_one_eq_one_iff.mp h with h | h
    · exact hq.ne_one h
    · exact hq2 h
  let d := orderOf (2 : ZMod q)
  have hdvp : d ∣ 2 * p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hz, neg_sq, one_pow]
  have hnp : ¬ d ∣ p := by
    intro h
    exact hneg (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hnd2 : ¬ d ∣ 2 := by
    intro h
    have hsq := orderOf_dvd_iff_pow_eq_one.mp h
    have hzero : (3 : ZMod q) = 0 := by linear_combination hsq
    have hqdiv : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp hzero
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqdiv)
  have hpd : p ∣ d := by
    by_contra h
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm
    exact hnd2 (hc.dvd_of_dvd_mul_right hdvp)
  obtain ⟨k, hk⟩ := hpd
  have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [← hk, mul_comm p 2]; exact hdvp)
  rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with h | h
  · exact (hnp (by simpa only [hk, h, mul_one] using dvd_refl p)).elim
  · have he : d = 2 * p := by rw [hk, h, mul_comm]
    rw [← he]
    exact ZMod.orderOf_dvd_card_sub_one hnz

example : 58 ∣ 59 - 1 := crowdSharpWagstaffDivisor 29 59
  (by decide) (by decide) (by decide) (by decide)
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b33-wagstaff-prime-divisor-congruence/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler–Lagrange Divisor Periodicity q ≡ 1 (mod C·p) for Prime Factors of Wagstaff Numbers (2^p + 1)/3 (`For prime p >= 5 and prime q | (2^p + 1)/3, 2p | (q - 1)  (C = 2)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (p q : ℕ), p.Prime → 5 ≤ p → q.Prime → q ∣ ((2 ^ p + 1) / 3) → C * (p : ℝ) ≤ (q : ℝ) - 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ (q : ℝ) - 1 = (k : ℝ) * C * (p : ℝ)

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro p q hp hp5 hq hdiv
  obtain ⟨k, hk⟩ := crowdSharpWagstaffDivisor p q hp hp5 hq hdiv
  have hq2 := hq.two_le
  have hkpos : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have heq : (q : ℝ) - 1 = (k : ℝ) * 2 * (p : ℝ) := calc
    _ = ((q - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    _ = _ := by rw [hk]; push_cast; ring
  have hkc : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
  have hpc : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
  refine ⟨?_, k, hkpos, heq⟩
  linarith only [heq, mul_le_mul_of_nonneg_right hkc hpc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
