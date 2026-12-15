import AmicableNumbersDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace AmicableNumbersDag.ThabitIbnQurraAmicableBuilder

open scoped BigOperators

private theorem pow_two_divisor_sum (k : ℕ) :
    (Nat.divisors (2 ^ k)).sum id + 1 = 2 * 2 ^ k := by
  simp only [Nat.sum_divisors_prime_pow Nat.prime_two, id_eq]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem prime_divisor_sum {p : ℕ} (h : p.Prime) : p.divisors.sum id = p + 1 := by
  rw [h.divisors, Finset.sum_pair h.ne_one.symm]
  exact Nat.add_comm _ _

private theorem sumDivisorsMul {x y : ℕ} (h : x.Coprime y) :
    (Nat.divisors (x * y)).sum id = (Nat.divisors x).sum id * (Nat.divisors y).sum id :=
  h.sum_divisors_mul
theorem thabit_ibn_qurra_amicable_ok : AmicableNumbersDag.Specs.ThabitIbnQurraAmicableBuilderSpec := by
  intro k hk p q r hp hq hr
  let t := 2 ^ (k - 1)
  let K := 2 ^ k
  have ht : 0 < t := pow_pos (by decide) _
  have hK : K = 2 * t := by
    change 2 ^ k = 2 * 2 ^ (k - 1)
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hR : 2 ^ (2 * k - 1) = 2 * t * t := by
    rw [show 2 * k - 1 = ((k - 1) + 1) + (k - 1) by omega, pow_add, pow_succ']
  have hP1 : p + 1 = 3 * t := by
    change 3 * t - 1 + 1 = 3 * t
    omega
  have hQ1 : q + 1 = 6 * t := by
    change 3 * K - 1 + 1 = 6 * t
    rw [hK]
    omega
  have hR1 : r + 1 = 18 * t * t := by
    change 9 * 2 ^ (2 * k - 1) - 1 + 1 = 18 * t * t
    have hpos : 0 < 9 * (2 * t * t) := by positivity
    rw [hR, Nat.sub_add_cancel (by omega : 1 ≤ 9 * (2 * t * t))]
    ring
  have hPQ : p ≠ q := by omega
  have hT : 2 ≤ t := by
    change 2 ≤ 2 ^ (k - 1)
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 1 by omega))
  have hp₂ : 2 ≠ p := by omega
  have hq₂ : 2 ≠ q := by omega
  have hr₂ : 2 ≠ r := by
    have hs : 4 ≤ t*t := Nat.mul_le_mul hT hT
    nlinarith only [hR1,hs]
  have copTwo (a : ℕ) (ha : a.Prime) (hne : 2 ≠ a) : K.Coprime a :=
    (Nat.coprime_pow_left_iff (by omega : 0 < k) 2 a).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp hd))
  have hKp := copTwo p hp hp₂
  have hKq := copTwo q hq hq₂
  have hKr := copTwo r hr hr₂
  have hpq := hp.coprime_iff_not_dvd.mpr (fun hd => hPQ ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hab : (K * p).Coprime q := Nat.Coprime.mul_left hKq hpq
  have hprod : (p + 1) * (q + 1) = r + 1 := by rw [hP1, hQ1, hR1]; ring
  have hdiff : p * q + p + q = r := by nlinarith only [hprod]
  have hkey : K * (p + q + 2) = r + 1 := by
    rw [show p + q + 2 = (p + 1) + (q + 1) by omega, hK, hP1, hQ1, hR1]
    ring
  let D := (Nat.divisors K).sum id
  have hD : D + 1 = 2 * K := pow_two_divisor_sum k
  have hCommon : D * (r + 1) = K * p * q + K * r := by
    apply Nat.add_right_cancel (m := r + 1)
    calc
      D * (r + 1) + (r + 1) = (D + 1) * (r + 1) := by ring
      _ = (2 * K) * (r + 1) := by rw [hD]
      _ = K * (r + (r + 2)) := by ring
      _ = K * (r + (p * q + p + q + 2)) := congrArg (fun z : ℕ => K * (r + (z + 2))) hdiff.symm
      _ = (K * p * q + K * r) + K * (p + q + 2) := by ring
      _ = _ := by rw [hkey]
  have hlt : K * p * q < K * r := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
  refine ⟨hlt, ?_, ?_⟩
  · rw [sumDivisorsMul hab, sumDivisorsMul hKp, prime_divisor_sum hp, prime_divisor_sum hq]
    simpa only [D, mul_assoc, Nat.add_comm 1] using (show D * (p + 1) * (q + 1) = _ by
      rw [mul_assoc, hprod]
      simpa only [Nat.mul_assoc] using hCommon)
  · rw [sumDivisorsMul hKr, prime_divisor_sum hr]
    simpa only [Nat.mul_assoc] using hCommon

end AmicableNumbersDag.ThabitIbnQurraAmicableBuilder
