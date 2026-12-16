/- CrowdSharp Record #45965 | factoring-stride-r32768 = -54.08 (exact: -1352/25)
   Contributor: ChubbyChaCha (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/fa/factoring-stride-r32768
   SHA-256: 1c10c2197d5cd07acedc2d14b7c3f5ae3b04a39a20f461a16a8c10784fb519c3
-/


import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: dyadic-atanh-log-brackets | Bound any positive real logarithm by dyadic normalization and a finite atanh series with rational remainder. -/
section CrowdSharpDonor

theorem crowdsharp_log_dyadic_atanh {y t l u : ℝ} (k N : ℕ)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy : y = 2 ^ k * ((1 + t) / (1 - t)))
    (hl : l ≤ Real.log 2) (hu : Real.log 2 ≤ u) :
    let S := ∑ i ∈ Finset.range N, t ^ (2 * i + 1) / (2 * i + 1)
    k * l + 2 * S ≤ Real.log y ∧
      Real.log y ≤ k * u + 2 * (S + t ^ (2 * N + 1) / (1 - t ^ 2)) := by
  have hn : (1 + t) / (1 - t) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  have hlog : Real.log y = k * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hy, Real.log_mul (by positivity) hn, Real.log_pow]
  have hlow := Real.sum_range_le_log_div ht0 ht1 N
  have hupp := Real.log_div_le_sum_range_add ht0 ht1 N
  have hkl := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have hku := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)
  dsimp only
  rw [hlog]
  exact ⟨by linarith, by linarith⟩

example :
    (2 / 3 : ℝ) ≤ Real.log (2 : ℝ) := by
  have h := crowdsharp_log_dyadic_atanh (y := 2) (t := 1 / 3)
    (l := 0) (u := 1) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])
  convert h.1 using 1 <;> norm_num [Finset.sum_range_succ]

end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Log₁₀ cap `L` on the quadratic-image survival product
    `∏_{i=1}^{182} (p_i + 1) / (2 * p_i)` (exact value ≈ 10^(-53.78), matching the Frontier A
    stride-traded remainder `≤ -53.55` vs baseline `-35.81`). -/
def StrideRemainderLog10Cap (L : ℝ) : Prop :=
  Real.log (∏ i ∈ Finset.Icc 1 182,
      (((Nat.nth Nat.Prime i : ℝ) + 1) / (2 * (Nat.nth Nat.Prime i : ℝ)))) / Real.log 10 ≤ L



private theorem certify_next_prime (i p q : ℕ) (hp : Nat.nth Nat.Prime i = p)
    (hq : Nat.Prime q) (hpq : p < q) (hnone : ∀ j, p < j → j < q → ¬Nat.Prime j) :
    Nat.nth Nat.Prime (i + 1) = q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hg := Nat.nth_strictMono hinf (Nat.lt_succ_self i)
  have hprim := Nat.nth_mem_of_infinite hinf (i+1)
  rw [hp] at hg
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have hm := Nat.le_nth_of_lt_nth_succ (k := i) (a := q) h hq
    rw [hp] at hm
    exact hpq.not_ge hm
  · exact le_of_not_gt (fun h => hnone _ hg h hprim)

private theorem prime_0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

private theorem prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  apply certify_next_prime 0 2 3 prime_0 (by norm_num) (by norm_num)
  intro j h₁ h₂
  omega

private theorem prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  apply certify_next_prime 1 3 5 prime_1 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  apply certify_next_prime 2 5 7 prime_2 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  apply certify_next_prime 3 7 11 prime_3 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  apply certify_next_prime 4 11 13 prime_4 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_6 : Nat.nth Nat.Prime 6 = 17 := by
  apply certify_next_prime 5 13 17 prime_5 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_7 : Nat.nth Nat.Prime 7 = 19 := by
  apply certify_next_prime 6 17 19 prime_6 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_8 : Nat.nth Nat.Prime 8 = 23 := by
  apply certify_next_prime 7 19 23 prime_7 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_9 : Nat.nth Nat.Prime 9 = 29 := by
  apply certify_next_prime 8 23 29 prime_8 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_10 : Nat.nth Nat.Prime 10 = 31 := by
  apply certify_next_prime 9 29 31 prime_9 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_11 : Nat.nth Nat.Prime 11 = 37 := by
  apply certify_next_prime 10 31 37 prime_10 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_12 : Nat.nth Nat.Prime 12 = 41 := by
  apply certify_next_prime 11 37 41 prime_11 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_13 : Nat.nth Nat.Prime 13 = 43 := by
  apply certify_next_prime 12 41 43 prime_12 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_14 : Nat.nth Nat.Prime 14 = 47 := by
  apply certify_next_prime 13 43 47 prime_13 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_15 : Nat.nth Nat.Prime 15 = 53 := by
  apply certify_next_prime 14 47 53 prime_14 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_16 : Nat.nth Nat.Prime 16 = 59 := by
  apply certify_next_prime 15 53 59 prime_15 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_17 : Nat.nth Nat.Prime 17 = 61 := by
  apply certify_next_prime 16 59 61 prime_16 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_18 : Nat.nth Nat.Prime 18 = 67 := by
  apply certify_next_prime 17 61 67 prime_17 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_19 : Nat.nth Nat.Prime 19 = 71 := by
  apply certify_next_prime 18 67 71 prime_18 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_20 : Nat.nth Nat.Prime 20 = 73 := by
  apply certify_next_prime 19 71 73 prime_19 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_21 : Nat.nth Nat.Prime 21 = 79 := by
  apply certify_next_prime 20 73 79 prime_20 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_22 : Nat.nth Nat.Prime 22 = 83 := by
  apply certify_next_prime 21 79 83 prime_21 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_23 : Nat.nth Nat.Prime 23 = 89 := by
  apply certify_next_prime 22 83 89 prime_22 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_24 : Nat.nth Nat.Prime 24 = 97 := by
  apply certify_next_prime 23 89 97 prime_23 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_25 : Nat.nth Nat.Prime 25 = 101 := by
  apply certify_next_prime 24 97 101 prime_24 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_26 : Nat.nth Nat.Prime 26 = 103 := by
  apply certify_next_prime 25 101 103 prime_25 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_27 : Nat.nth Nat.Prime 27 = 107 := by
  apply certify_next_prime 26 103 107 prime_26 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_28 : Nat.nth Nat.Prime 28 = 109 := by
  apply certify_next_prime 27 107 109 prime_27 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_29 : Nat.nth Nat.Prime 29 = 113 := by
  apply certify_next_prime 28 109 113 prime_28 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_30 : Nat.nth Nat.Prime 30 = 127 := by
  apply certify_next_prime 29 113 127 prime_29 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_31 : Nat.nth Nat.Prime 31 = 131 := by
  apply certify_next_prime 30 127 131 prime_30 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_32 : Nat.nth Nat.Prime 32 = 137 := by
  apply certify_next_prime 31 131 137 prime_31 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_33 : Nat.nth Nat.Prime 33 = 139 := by
  apply certify_next_prime 32 137 139 prime_32 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_34 : Nat.nth Nat.Prime 34 = 149 := by
  apply certify_next_prime 33 139 149 prime_33 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_35 : Nat.nth Nat.Prime 35 = 151 := by
  apply certify_next_prime 34 149 151 prime_34 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_36 : Nat.nth Nat.Prime 36 = 157 := by
  apply certify_next_prime 35 151 157 prime_35 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_37 : Nat.nth Nat.Prime 37 = 163 := by
  apply certify_next_prime 36 157 163 prime_36 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_38 : Nat.nth Nat.Prime 38 = 167 := by
  apply certify_next_prime 37 163 167 prime_37 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_39 : Nat.nth Nat.Prime 39 = 173 := by
  apply certify_next_prime 38 167 173 prime_38 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_40 : Nat.nth Nat.Prime 40 = 179 := by
  apply certify_next_prime 39 173 179 prime_39 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_41 : Nat.nth Nat.Prime 41 = 181 := by
  apply certify_next_prime 40 179 181 prime_40 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_42 : Nat.nth Nat.Prime 42 = 191 := by
  apply certify_next_prime 41 181 191 prime_41 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_43 : Nat.nth Nat.Prime 43 = 193 := by
  apply certify_next_prime 42 191 193 prime_42 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_44 : Nat.nth Nat.Prime 44 = 197 := by
  apply certify_next_prime 43 193 197 prime_43 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_45 : Nat.nth Nat.Prime 45 = 199 := by
  apply certify_next_prime 44 197 199 prime_44 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_46 : Nat.nth Nat.Prime 46 = 211 := by
  apply certify_next_prime 45 199 211 prime_45 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_47 : Nat.nth Nat.Prime 47 = 223 := by
  apply certify_next_prime 46 211 223 prime_46 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_48 : Nat.nth Nat.Prime 48 = 227 := by
  apply certify_next_prime 47 223 227 prime_47 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_49 : Nat.nth Nat.Prime 49 = 229 := by
  apply certify_next_prime 48 227 229 prime_48 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_50 : Nat.nth Nat.Prime 50 = 233 := by
  apply certify_next_prime 49 229 233 prime_49 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_51 : Nat.nth Nat.Prime 51 = 239 := by
  apply certify_next_prime 50 233 239 prime_50 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_52 : Nat.nth Nat.Prime 52 = 241 := by
  apply certify_next_prime 51 239 241 prime_51 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_53 : Nat.nth Nat.Prime 53 = 251 := by
  apply certify_next_prime 52 241 251 prime_52 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_54 : Nat.nth Nat.Prime 54 = 257 := by
  apply certify_next_prime 53 251 257 prime_53 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_55 : Nat.nth Nat.Prime 55 = 263 := by
  apply certify_next_prime 54 257 263 prime_54 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_56 : Nat.nth Nat.Prime 56 = 269 := by
  apply certify_next_prime 55 263 269 prime_55 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_57 : Nat.nth Nat.Prime 57 = 271 := by
  apply certify_next_prime 56 269 271 prime_56 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_58 : Nat.nth Nat.Prime 58 = 277 := by
  apply certify_next_prime 57 271 277 prime_57 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_59 : Nat.nth Nat.Prime 59 = 281 := by
  apply certify_next_prime 58 277 281 prime_58 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_60 : Nat.nth Nat.Prime 60 = 283 := by
  apply certify_next_prime 59 281 283 prime_59 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_61 : Nat.nth Nat.Prime 61 = 293 := by
  apply certify_next_prime 60 283 293 prime_60 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_62 : Nat.nth Nat.Prime 62 = 307 := by
  apply certify_next_prime 61 293 307 prime_61 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_63 : Nat.nth Nat.Prime 63 = 311 := by
  apply certify_next_prime 62 307 311 prime_62 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_64 : Nat.nth Nat.Prime 64 = 313 := by
  apply certify_next_prime 63 311 313 prime_63 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_65 : Nat.nth Nat.Prime 65 = 317 := by
  apply certify_next_prime 64 313 317 prime_64 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_66 : Nat.nth Nat.Prime 66 = 331 := by
  apply certify_next_prime 65 317 331 prime_65 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_67 : Nat.nth Nat.Prime 67 = 337 := by
  apply certify_next_prime 66 331 337 prime_66 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_68 : Nat.nth Nat.Prime 68 = 347 := by
  apply certify_next_prime 67 337 347 prime_67 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_69 : Nat.nth Nat.Prime 69 = 349 := by
  apply certify_next_prime 68 347 349 prime_68 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_70 : Nat.nth Nat.Prime 70 = 353 := by
  apply certify_next_prime 69 349 353 prime_69 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_71 : Nat.nth Nat.Prime 71 = 359 := by
  apply certify_next_prime 70 353 359 prime_70 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_72 : Nat.nth Nat.Prime 72 = 367 := by
  apply certify_next_prime 71 359 367 prime_71 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_73 : Nat.nth Nat.Prime 73 = 373 := by
  apply certify_next_prime 72 367 373 prime_72 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_74 : Nat.nth Nat.Prime 74 = 379 := by
  apply certify_next_prime 73 373 379 prime_73 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_75 : Nat.nth Nat.Prime 75 = 383 := by
  apply certify_next_prime 74 379 383 prime_74 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_76 : Nat.nth Nat.Prime 76 = 389 := by
  apply certify_next_prime 75 383 389 prime_75 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_77 : Nat.nth Nat.Prime 77 = 397 := by
  apply certify_next_prime 76 389 397 prime_76 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_78 : Nat.nth Nat.Prime 78 = 401 := by
  apply certify_next_prime 77 397 401 prime_77 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_79 : Nat.nth Nat.Prime 79 = 409 := by
  apply certify_next_prime 78 401 409 prime_78 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_80 : Nat.nth Nat.Prime 80 = 419 := by
  apply certify_next_prime 79 409 419 prime_79 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_81 : Nat.nth Nat.Prime 81 = 421 := by
  apply certify_next_prime 80 419 421 prime_80 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_82 : Nat.nth Nat.Prime 82 = 431 := by
  apply certify_next_prime 81 421 431 prime_81 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_83 : Nat.nth Nat.Prime 83 = 433 := by
  apply certify_next_prime 82 431 433 prime_82 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_84 : Nat.nth Nat.Prime 84 = 439 := by
  apply certify_next_prime 83 433 439 prime_83 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_85 : Nat.nth Nat.Prime 85 = 443 := by
  apply certify_next_prime 84 439 443 prime_84 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_86 : Nat.nth Nat.Prime 86 = 449 := by
  apply certify_next_prime 85 443 449 prime_85 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_87 : Nat.nth Nat.Prime 87 = 457 := by
  apply certify_next_prime 86 449 457 prime_86 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_88 : Nat.nth Nat.Prime 88 = 461 := by
  apply certify_next_prime 87 457 461 prime_87 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_89 : Nat.nth Nat.Prime 89 = 463 := by
  apply certify_next_prime 88 461 463 prime_88 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_90 : Nat.nth Nat.Prime 90 = 467 := by
  apply certify_next_prime 89 463 467 prime_89 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_91 : Nat.nth Nat.Prime 91 = 479 := by
  apply certify_next_prime 90 467 479 prime_90 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_92 : Nat.nth Nat.Prime 92 = 487 := by
  apply certify_next_prime 91 479 487 prime_91 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_93 : Nat.nth Nat.Prime 93 = 491 := by
  apply certify_next_prime 92 487 491 prime_92 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_94 : Nat.nth Nat.Prime 94 = 499 := by
  apply certify_next_prime 93 491 499 prime_93 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_95 : Nat.nth Nat.Prime 95 = 503 := by
  apply certify_next_prime 94 499 503 prime_94 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_96 : Nat.nth Nat.Prime 96 = 509 := by
  apply certify_next_prime 95 503 509 prime_95 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_97 : Nat.nth Nat.Prime 97 = 521 := by
  apply certify_next_prime 96 509 521 prime_96 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_98 : Nat.nth Nat.Prime 98 = 523 := by
  apply certify_next_prime 97 521 523 prime_97 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_99 : Nat.nth Nat.Prime 99 = 541 := by
  apply certify_next_prime 98 523 541 prime_98 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_100 : Nat.nth Nat.Prime 100 = 547 := by
  apply certify_next_prime 99 541 547 prime_99 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_101 : Nat.nth Nat.Prime 101 = 557 := by
  apply certify_next_prime 100 547 557 prime_100 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_102 : Nat.nth Nat.Prime 102 = 563 := by
  apply certify_next_prime 101 557 563 prime_101 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_103 : Nat.nth Nat.Prime 103 = 569 := by
  apply certify_next_prime 102 563 569 prime_102 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_104 : Nat.nth Nat.Prime 104 = 571 := by
  apply certify_next_prime 103 569 571 prime_103 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_105 : Nat.nth Nat.Prime 105 = 577 := by
  apply certify_next_prime 104 571 577 prime_104 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_106 : Nat.nth Nat.Prime 106 = 587 := by
  apply certify_next_prime 105 577 587 prime_105 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_107 : Nat.nth Nat.Prime 107 = 593 := by
  apply certify_next_prime 106 587 593 prime_106 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_108 : Nat.nth Nat.Prime 108 = 599 := by
  apply certify_next_prime 107 593 599 prime_107 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_109 : Nat.nth Nat.Prime 109 = 601 := by
  apply certify_next_prime 108 599 601 prime_108 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_110 : Nat.nth Nat.Prime 110 = 607 := by
  apply certify_next_prime 109 601 607 prime_109 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_111 : Nat.nth Nat.Prime 111 = 613 := by
  apply certify_next_prime 110 607 613 prime_110 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_112 : Nat.nth Nat.Prime 112 = 617 := by
  apply certify_next_prime 111 613 617 prime_111 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_113 : Nat.nth Nat.Prime 113 = 619 := by
  apply certify_next_prime 112 617 619 prime_112 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_114 : Nat.nth Nat.Prime 114 = 631 := by
  apply certify_next_prime 113 619 631 prime_113 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_115 : Nat.nth Nat.Prime 115 = 641 := by
  apply certify_next_prime 114 631 641 prime_114 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_116 : Nat.nth Nat.Prime 116 = 643 := by
  apply certify_next_prime 115 641 643 prime_115 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_117 : Nat.nth Nat.Prime 117 = 647 := by
  apply certify_next_prime 116 643 647 prime_116 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_118 : Nat.nth Nat.Prime 118 = 653 := by
  apply certify_next_prime 117 647 653 prime_117 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_119 : Nat.nth Nat.Prime 119 = 659 := by
  apply certify_next_prime 118 653 659 prime_118 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_120 : Nat.nth Nat.Prime 120 = 661 := by
  apply certify_next_prime 119 659 661 prime_119 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_121 : Nat.nth Nat.Prime 121 = 673 := by
  apply certify_next_prime 120 661 673 prime_120 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_122 : Nat.nth Nat.Prime 122 = 677 := by
  apply certify_next_prime 121 673 677 prime_121 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_123 : Nat.nth Nat.Prime 123 = 683 := by
  apply certify_next_prime 122 677 683 prime_122 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_124 : Nat.nth Nat.Prime 124 = 691 := by
  apply certify_next_prime 123 683 691 prime_123 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_125 : Nat.nth Nat.Prime 125 = 701 := by
  apply certify_next_prime 124 691 701 prime_124 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_126 : Nat.nth Nat.Prime 126 = 709 := by
  apply certify_next_prime 125 701 709 prime_125 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_127 : Nat.nth Nat.Prime 127 = 719 := by
  apply certify_next_prime 126 709 719 prime_126 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_128 : Nat.nth Nat.Prime 128 = 727 := by
  apply certify_next_prime 127 719 727 prime_127 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_129 : Nat.nth Nat.Prime 129 = 733 := by
  apply certify_next_prime 128 727 733 prime_128 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_130 : Nat.nth Nat.Prime 130 = 739 := by
  apply certify_next_prime 129 733 739 prime_129 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_131 : Nat.nth Nat.Prime 131 = 743 := by
  apply certify_next_prime 130 739 743 prime_130 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_132 : Nat.nth Nat.Prime 132 = 751 := by
  apply certify_next_prime 131 743 751 prime_131 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_133 : Nat.nth Nat.Prime 133 = 757 := by
  apply certify_next_prime 132 751 757 prime_132 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_134 : Nat.nth Nat.Prime 134 = 761 := by
  apply certify_next_prime 133 757 761 prime_133 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_135 : Nat.nth Nat.Prime 135 = 769 := by
  apply certify_next_prime 134 761 769 prime_134 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_136 : Nat.nth Nat.Prime 136 = 773 := by
  apply certify_next_prime 135 769 773 prime_135 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_137 : Nat.nth Nat.Prime 137 = 787 := by
  apply certify_next_prime 136 773 787 prime_136 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_138 : Nat.nth Nat.Prime 138 = 797 := by
  apply certify_next_prime 137 787 797 prime_137 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_139 : Nat.nth Nat.Prime 139 = 809 := by
  apply certify_next_prime 138 797 809 prime_138 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_140 : Nat.nth Nat.Prime 140 = 811 := by
  apply certify_next_prime 139 809 811 prime_139 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_141 : Nat.nth Nat.Prime 141 = 821 := by
  apply certify_next_prime 140 811 821 prime_140 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_142 : Nat.nth Nat.Prime 142 = 823 := by
  apply certify_next_prime 141 821 823 prime_141 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_143 : Nat.nth Nat.Prime 143 = 827 := by
  apply certify_next_prime 142 823 827 prime_142 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_144 : Nat.nth Nat.Prime 144 = 829 := by
  apply certify_next_prime 143 827 829 prime_143 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_145 : Nat.nth Nat.Prime 145 = 839 := by
  apply certify_next_prime 144 829 839 prime_144 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_146 : Nat.nth Nat.Prime 146 = 853 := by
  apply certify_next_prime 145 839 853 prime_145 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_147 : Nat.nth Nat.Prime 147 = 857 := by
  apply certify_next_prime 146 853 857 prime_146 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_148 : Nat.nth Nat.Prime 148 = 859 := by
  apply certify_next_prime 147 857 859 prime_147 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_149 : Nat.nth Nat.Prime 149 = 863 := by
  apply certify_next_prime 148 859 863 prime_148 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_150 : Nat.nth Nat.Prime 150 = 877 := by
  apply certify_next_prime 149 863 877 prime_149 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_151 : Nat.nth Nat.Prime 151 = 881 := by
  apply certify_next_prime 150 877 881 prime_150 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_152 : Nat.nth Nat.Prime 152 = 883 := by
  apply certify_next_prime 151 881 883 prime_151 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_153 : Nat.nth Nat.Prime 153 = 887 := by
  apply certify_next_prime 152 883 887 prime_152 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_154 : Nat.nth Nat.Prime 154 = 907 := by
  apply certify_next_prime 153 887 907 prime_153 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_155 : Nat.nth Nat.Prime 155 = 911 := by
  apply certify_next_prime 154 907 911 prime_154 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_156 : Nat.nth Nat.Prime 156 = 919 := by
  apply certify_next_prime 155 911 919 prime_155 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_157 : Nat.nth Nat.Prime 157 = 929 := by
  apply certify_next_prime 156 919 929 prime_156 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_158 : Nat.nth Nat.Prime 158 = 937 := by
  apply certify_next_prime 157 929 937 prime_157 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_159 : Nat.nth Nat.Prime 159 = 941 := by
  apply certify_next_prime 158 937 941 prime_158 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_160 : Nat.nth Nat.Prime 160 = 947 := by
  apply certify_next_prime 159 941 947 prime_159 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_161 : Nat.nth Nat.Prime 161 = 953 := by
  apply certify_next_prime 160 947 953 prime_160 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_162 : Nat.nth Nat.Prime 162 = 967 := by
  apply certify_next_prime 161 953 967 prime_161 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_163 : Nat.nth Nat.Prime 163 = 971 := by
  apply certify_next_prime 162 967 971 prime_162 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_164 : Nat.nth Nat.Prime 164 = 977 := by
  apply certify_next_prime 163 971 977 prime_163 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_165 : Nat.nth Nat.Prime 165 = 983 := by
  apply certify_next_prime 164 977 983 prime_164 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_166 : Nat.nth Nat.Prime 166 = 991 := by
  apply certify_next_prime 165 983 991 prime_165 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_167 : Nat.nth Nat.Prime 167 = 997 := by
  apply certify_next_prime 166 991 997 prime_166 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_168 : Nat.nth Nat.Prime 168 = 1009 := by
  apply certify_next_prime 167 997 1009 prime_167 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_169 : Nat.nth Nat.Prime 169 = 1013 := by
  apply certify_next_prime 168 1009 1013 prime_168 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_170 : Nat.nth Nat.Prime 170 = 1019 := by
  apply certify_next_prime 169 1013 1019 prime_169 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_171 : Nat.nth Nat.Prime 171 = 1021 := by
  apply certify_next_prime 170 1019 1021 prime_170 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_172 : Nat.nth Nat.Prime 172 = 1031 := by
  apply certify_next_prime 171 1021 1031 prime_171 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_173 : Nat.nth Nat.Prime 173 = 1033 := by
  apply certify_next_prime 172 1031 1033 prime_172 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_174 : Nat.nth Nat.Prime 174 = 1039 := by
  apply certify_next_prime 173 1033 1039 prime_173 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_175 : Nat.nth Nat.Prime 175 = 1049 := by
  apply certify_next_prime 174 1039 1049 prime_174 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_176 : Nat.nth Nat.Prime 176 = 1051 := by
  apply certify_next_prime 175 1049 1051 prime_175 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_177 : Nat.nth Nat.Prime 177 = 1061 := by
  apply certify_next_prime 176 1051 1061 prime_176 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_178 : Nat.nth Nat.Prime 178 = 1063 := by
  apply certify_next_prime 177 1061 1063 prime_177 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_179 : Nat.nth Nat.Prime 179 = 1069 := by
  apply certify_next_prime 178 1063 1069 prime_178 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_180 : Nat.nth Nat.Prime 180 = 1087 := by
  apply certify_next_prime 179 1069 1087 prime_179 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_181 : Nat.nth Nat.Prime 181 = 1091 := by
  apply certify_next_prime 180 1087 1091 prime_180 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private theorem prime_182 : Nat.nth Nat.Prime 182 = 1093 := by
  apply certify_next_prime 181 1091 1093 prime_181 (by norm_num) (by norm_num)
  intro j h₁ h₂
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def factor (i : ℕ) : ℝ :=
    ((Nat.nth Nat.Prime (i+1) : ℝ) + 1) / (2 * (Nat.nth Nat.Prime (i+1) : ℝ))

private theorem chunk_0 :
    (∏ j ∈ Finset.range 12, factor (0 + j)) = (52254720 / 76253198879 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_1, prime_2, prime_3, prime_4, prime_5, prime_6, prime_7, prime_8, prime_9, prime_10, prime_11, prime_12]

private theorem prefix_12 :
    (∏ j ∈ Finset.range 12, factor j) = (52254720 / 76253198879 : ℝ) := by
  simpa only [Nat.zero_add] using chunk_0

private theorem chunk_12 :
    (∏ j ∈ Finset.range 12, factor (12 + j)) = (2224240030526976000 / 7577866777227375087367 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_13, prime_14, prime_15, prime_16, prime_17, prime_18, prime_19, prime_20, prime_21, prime_22, prime_23, prime_24]

private theorem prefix_24 :
    (∏ j ∈ Finset.range 24, factor j) = (541878791024148480000 / 2694014995838881344684929537 : ℝ) := by
  have h := Finset.prod_range_add factor 12 12
  change (∏ j ∈ Finset.range 24, factor j) = _ at h
  rw [h, prefix_12, chunk_12]
  norm_num

private theorem chunk_24 :
    (∏ j ∈ Finset.range 12, factor (24 + j)) = (4124561769245998080000 / 15343363347736655767223341 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_25, prime_26, prime_27, prime_28, prime_29, prime_30, prime_31, prime_32, prime_33, prime_34, prime_35, prime_36]

private theorem prefix_36 :
    (∏ j ∈ Finset.range 36, factor j) = (94619725880506511941582612070400000000 / 1749936537208721528520879643954955339690231858377 : ℝ) := by
  have h := Finset.prod_range_add factor 24 12
  change (∏ j ∈ Finset.range 36, factor j) = _ at h
  rw [h, prefix_24, chunk_24]
  norm_num

private theorem chunk_36 :
    (∏ j ∈ Finset.range 12, factor (36 + j)) = (612354895245014777856000 / 2355076066202037224988149653 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_37, prime_38, prime_39, prime_40, prime_41, prime_42, prime_43, prime_44, prime_45, prime_46, prime_47, prime_48]

private theorem prefix_48 :
    (∏ j ∈ Finset.range 48, factor j) = (9478844986792073090441146477136802645383577600000000000 / 674214020165844765528248394267547837097740976941129522733965252019669 : ℝ) := by
  have h := Finset.prod_range_add factor 36 12
  change (∏ j ∈ Finset.range 48, factor j) = _ at h
  rw [h, prefix_36, chunk_36]
  norm_num

private theorem chunk_48 :
    (∏ j ∈ Finset.range 12, factor (48 + j)) = (21418025891981763268224000 / 83726519025841242979959976427 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_49, prime_50, prime_51, prime_52, prime_53, prime_54, prime_55, prime_56, prime_57, prime_58, prime_59, prime_60]

private theorem prefix_60 :
    (∏ j ∈ Finset.range 60, factor j) = (10178772265675608076783324372127280161160288754584568568217600000000000000 / 2830227538743914063326693201387668748389938366624860159855387377067026852578907606033394087 : ℝ) := by
  have h := Finset.prod_range_add factor 48 12
  change (∏ j ∈ Finset.range 60, factor j) = _ at h
  rw [h, prefix_48, chunk_48]
  norm_num

private theorem chunk_60 :
    (∏ j ∈ Finset.range 12, factor (60 + j)) = (441473982995010801483648000 / 1743885630918114517880031513289 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_61, prime_62, prime_63, prime_64, prime_65, prime_66, prime_67, prime_68, prime_69, prime_70, prime_71, prime_72]

private theorem prefix_72 :
    (∏ j ∈ Finset.range 72, factor j) = (5844814821146133884281563792667032286308558586882639754793846022148143133491200000000000000000 / 6419624047797693605749766385155027324287821053097901078203755807664731721131511235242759189632883880390491258851467 : ℝ) := by
  have h := Finset.prod_range_add factor 60 12
  change (∏ j ∈ Finset.range 72, factor j) = _ at h
  rw [h, prefix_60, chunk_60]
  norm_num

private theorem chunk_72 :
    (∏ j ∈ Finset.range 12, factor (72 + j)) = (4983930279185634954777600000 / 19818939413097309267215847601751 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_73, prime_74, prime_75, prime_76, prime_77, prime_78, prime_79, prime_80, prime_81, prime_82, prime_83, prime_84]

private theorem prefix_84 :
    (∏ j ∈ Finset.range 84, factor j) = (10354577429605119778941988979897358868659267320180562180742427417588580500921875721764460298240000000000000000000000 / 45225114060848557196886517687901125868008323073203182854351028248223271457036757243082236129738987087209989301160436484269607495371924737459 : ℝ) := by
  have h := Finset.prod_range_add factor 72 12
  change (∏ j ∈ Finset.range 84, factor j) = _ at h
  rw [h, prefix_72, chunk_72]
  norm_num

private theorem chunk_84 :
    (∏ j ∈ Finset.range 12, factor (84 + j)) = (33197371776723665871360000000 / 132585900934150819093652613195841 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_85, prime_86, prime_87, prime_88, prime_89, prime_90, prime_91, prime_92, prime_93, prime_94, prime_95, prime_96]

private theorem prefix_96 :
    (∏ j ∈ Finset.range 96, factor j) = (24607685340502031961680000155207447756990578539970812702626480730291741631475310599532411604419888721644067225600000000000000000000000000000 / 429251377522180403979971494010638884243181901260761845010750029757689380188373603455341745688561571427592750154477400021094458622705795573013860057663053112213289632451 : ℝ) := by
  have h := Finset.prod_range_add factor 84 12
  change (∏ j ∈ Finset.range 96, factor j) = _ at h
  rw [h, prefix_84, chunk_84]
  norm_num

private theorem chunk_96 :
    (∏ j ∈ Finset.range 12, factor (96 + j)) = (246518055994402166666996304000 / 988396954200290750945191570408517 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_97, prime_98, prime_99, prime_100, prime_101, prime_102, prime_103, prime_104, prime_105, prime_106, prime_107, prime_108]

private theorem prefix_108 :
    (∏ j ∈ Finset.range 108, factor j) = (1247263879410101794602699883413810717929089288144738485447551533632307344738372493547698803137604902412525244252555357156409553715200000000000000000000000000000000 / 87233227753058515567767236752168199054786167974736443373054956671131671919219397795662353404044671531547909151990105537987278506033779307792140571706898636704206201230296723626257058052054476691 : ℝ) := by
  have h := Finset.prod_range_add factor 96 12
  change (∏ j ∈ Finset.range 108, factor j) = _ at h
  rw [h, prefix_96, chunk_96]
  norm_num

private theorem chunk_108 :
    (∏ j ∈ Finset.range 12, factor (108 + j)) = (1017141352502644815570467481600 / 4087917743101388814280883437683761 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_109, prime_110, prime_111, prime_112, prime_113, prime_114, prime_115, prime_116, prime_117, prime_118, prime_119, prime_120]

private theorem prefix_120 :
    (∏ j ∈ Finset.range 120, factor j) = (10392637687944875173422027744369966927583814419181955378212900096704328887986587569315313609346202371327529700696586196893813790660012256654933360640000000000000000000000000000000000 / 2921260060469028539134842035719120841418021761265663838572883093449469838698711914141729770640611863604891716391461069360642977942361947429885977070940579399052106494293092340510887140235937105213033155182335734776827 : ℝ) := by
  have h := Finset.prod_range_add factor 108 12
  change (∏ j ∈ Finset.range 120, factor j) = _ at h
  rw [h, prefix_108, chunk_108]
  norm_num

private theorem chunk_120 :
    (∏ j ∈ Finset.range 12, factor (120 + j)) = (4192467754351285514780752896000 / 16885238610247545972028531293741011 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_121, prime_122, prime_123, prime_124, prime_125, prime_126, prime_127, prime_128, prime_129, prime_130, prime_131, prime_132]

private theorem prefix_132 :
    (∏ j ∈ Finset.range 132, factor j) = (18020838983910137389176379827727146971388160714036378881724944179579729797132392966448307018099728651041905960353744659151782484888879719313044319427890243470769520640000000000000000000000000000000000000 / 20401256280187413985818628276163494641763206771787458704437843519012203206792399881370118179172406136265922495545485985131670316581328523358549422072390465744483447125272060820600120453724816759549513604716292027212697913820944200294057117707 : ℝ) := by
  have h := Finset.prod_range_add factor 120 12
  change (∏ j ∈ Finset.range 132, factor j) = _ at h
  rw [h, prefix_120, chunk_120]
  norm_num

private theorem chunk_132 :
    (∏ j ∈ Finset.range 12, factor (132 + j)) = (16179814204068987547364711268000 / 65281756617227908700623370073907921 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_133, prime_134, prime_135, prime_136, prime_137, prime_138, prime_139, prime_140, prime_141, prime_142, prime_143, prime_144]

private theorem prefix_144 :
    (∏ j ∈ Finset.range 144, factor j) = (30749593534360786263858127673218140619881148874178592388594099821327141144747742602760764901483077032729301756690164000311747871739917342153604461231982039749118798770703891559815336427520000000000000000000000000000000000000000 / 140455770466043394648429775169537550134526566947824318001393599447512777895607550615172652406612929285158570684763678912175858327891428461656067114258950626583084608228090729648032911947327487147583969436270521558682249320255747842991990791358561465879262403012376853747 : ℝ) := by
  have h := Finset.prod_range_add factor 132 12
  change (∏ j ∈ Finset.range 144, factor j) = _ at h
  rw [h, prefix_132, chunk_132]
  norm_num

private theorem chunk_144 :
    (∏ j ∈ Finset.range 12, factor (144 + j)) = (51709880767585997426037055488000 / 208928061167713657211900666034853573 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_145, prime_146, prime_147, prime_148, prime_149, prime_150, prime_151, prime_152, prime_153, prime_154, prime_155, prime_156]

private theorem prefix_156 :
    (∏ j ∈ Finset.range 156, factor j) = (15955945283268236359440220443801467030438118643876301745812051859934724944458098229844824126606326651438614667295804852289277030387756448269802046732763918392919538058989753271441222386939761798389800548350033920000000000000000000000000000000000000000000 / 294473340524498647578393153926253345888036035106620390002439847337426965322017081390329057807489918390638922052124420346359031839337150595926688377089834044751711434452624067088604703714886395990995798853161472500432217998231757019417929262744666180549914835915912034862474817458144417935447925075827 : ℝ) := by
  have h := Finset.prod_range_add factor 144 12
  change (∏ j ∈ Finset.range 156, factor j) = _ at h
  rw [h, prefix_144, chunk_144]
  norm_num

private theorem chunk_156 :
    (∏ j ∈ Finset.range 12, factor (156 + j)) = (164275431446558769753989049523200 / 664571285470059262459163203336170383 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_157, prime_158, prime_159, prime_160, prime_161, prime_162, prime_163, prime_164, prime_165, prime_166, prime_167, prime_168]

private theorem prefix_168 :
    (∏ j ∈ Finset.range 168, factor j) = (319069749235039831532729685330542925381544125070866531647574641494395637839715892663493452334350289183170559820756936802190562678217233403674944796991205803619524318292261762922537456749420063205671056073232810467034350312860273344512000000000000000000000000000000000000000000000 / 23821989657384204290591354131819767707858400340708598031893309868248375947028649454737826712089855616996183157875910065333180632169048837507272753327690522836895176867813399790815449516486381336494495731863589232027658914210068707521026294034810215544591395547066525304738329412473039784462767708451186308331897424669705254300993 : ℝ) := by
  have h := Finset.prod_range_add factor 156 12
  change (∏ j ∈ Finset.range 168, factor j) = _ at h
  rw [h, prefix_156, chunk_156]
  norm_num

private theorem chunk_168 :
    (∏ j ∈ Finset.range 12, factor (168 + j)) = (416146749352733337008752281600000 / 1685070236741475143909366649624336569 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_169, prime_170, prime_171, prime_172, prime_173, prime_174, prime_175, prime_176, prime_177, prime_178, prime_179, prime_180]

private theorem prefix_180 :
    (∏ j ∈ Finset.range 180, factor j) = (6915976819675691450808611440486611210004298982371834989888169988428782827161356173153299888902495262613593413563164167880426982735378463261364142967378198396873933667168567194017121228288488078292678101233322254225786445526944856639363309226577926470552780800000000000000000000000000000000000000000000000000 / 2090823779968819911247220297457868648945885639091595331079102224853897304196901765442848484153061966083355220761152064337224225121955161269728537687426608864648810745219771673242509877116095456517981491561075299856050195160614376873073551668321440242590388203662564385125135044757316744161550556628626209264868880490528483877002970225134689307599644694724280583 : ℝ) := by
  have h := Finset.prod_range_add factor 168 12
  change (∏ j ∈ Finset.range 180, factor j) = _ at h
  rw [h, prefix_168, chunk_168]
  norm_num

private theorem chunk_180 :
    (∏ j ∈ Finset.range 2, factor (180 + j)) = (298662 / 1192463 : ℝ) := by
  norm_num [Finset.prod_range_succ, factor, prime_181, prime_182]

private theorem prefix_182 :
    (∏ j ∈ Finset.range 182, factor j) = (3776123343542927532141501846505689720662347244375021904478940813682115423630100470541701739340762413387022003805487635662713132573516640940704822060188496324693167782274037687933348190645514490747802243273393950807279399257711891725092366837711547852921818316800000000000000000000000000000000000000000000000000 / 4558007307372868186152822774346439529667198586559563150428847305952381976333729561106536438681193292982917763463447301820401117297261457903444792022599261949845913725186480052632144525768721273063622967772202075488565235597461977493959609950752448987203038553023898563765034571986186831248839234751446975098013418348038514569328323370337819041696883202202924674307 : ℝ) := by
  have h := Finset.prod_range_add factor 180 2
  change (∏ j ∈ Finset.range 182, factor j) = _ at h
  rw [h, prefix_180, chunk_180]
  norm_num


theorem target_bound : StrideRemainderLog10Cap (-5408172884542 / 100000000000 : ℝ) := by
  have hI : Finset.Icc 1 182 = (Finset.range 182).image Nat.succ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨n-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  unfold StrideRemainderLog10Cap
  rw [hI, Finset.prod_image (fun a _ b _ h => Nat.succ.inj h)]
  change Real.log (∏ i ∈ Finset.range 182, factor i) / Real.log 10 ≤ _
  rw [prefix_182]
  have hden : 0 < Real.log 10 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hden).2
  have hcmp : (3776123343542927532141501846505689720662347244375021904478940813682115423630100470541701739340762413387022003805487635662713132573516640940704822060188496324693167782274037687933348190645514490747802243273393950807279399257711891725092366837711547852921818316800000000000000000000000000000000000000000000000000 / 4558007307372868186152822774346439529667198586559563150428847305952381976333729561106536438681193292982917763463447301820401117297261457903444792022599261949845913725186480052632144525768721273063622967772202075488565235597461977493959609950752448987203038553023898563765034571986186831248839234751446975098013418348038514569328323370337819041696883202202924674307 : ℝ) ≤
      ((82845925618302687640 : ℝ) / 10 ^ 20) / 10 ^ (54 : ℕ) := by norm_num
  have hp : 0 < (3776123343542927532141501846505689720662347244375021904478940813682115423630100470541701739340762413387022003805487635662713132573516640940704822060188496324693167782274037687933348190645514490747802243273393950807279399257711891725092366837711547852921818316800000000000000000000000000000000000000000000000000 / 4558007307372868186152822774346439529667198586559563150428847305952381976333729561106536438681193292982917763463447301820401117297261457903444792022599261949845913725186480052632144525768721273063622967772202075488565235597461977493959609950752448987203038553023898563765034571986186831248839234751446975098013418348038514569328323370337819041696883202202924674307 : ℝ) := by positivity
  have hlog := Real.log_le_log hp hcmp
  have hsplit : Real.log (((82845925618302687640 : ℝ) / 10 ^ 20) / 10 ^ (54 : ℕ)) =
      -Real.log ((10 ^ 20 : ℝ) / 82845925618302687640) - 54 * Real.log 10 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      ← Real.log_inv, inv_div]
    norm_num
  rw [hsplit] at hlog
  have h2 := crowdsharp_log_dyadic_atanh (y := 2) (t := 1 / 3)
    (l := 0) (u := 1) 0 20 (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])
  have h2upper : Real.log 2 ≤ (693147180559945310 : ℝ) / 10 ^ 18 :=
    h2.2.trans (by norm_num [Finset.sum_range_succ])
  have h10 := crowdsharp_log_dyadic_atanh (y := 10) (t := 1 / 9)
    (l := 0) (u := 693147180559945310 / 10 ^ 18) 3 11
    (by norm_num) (by norm_num) (by norm_num) (Real.log_nonneg (by norm_num)) h2upper
  have h10upper : Real.log 10 ≤ (2302585092994045688 : ℝ) / 10 ^ 18 :=
    h10.2.trans (by norm_num [Finset.sum_range_succ])
  have hw := crowdsharp_log_dyadic_atanh (y := 10 ^ 20 / 82845925618302687640)
    (t := 17154074381697312360 / 182845925618302687640) (l := 0) (u := 1) 0 9
    (by norm_num) (by norm_num) (by norm_num) (Real.log_nonneg (by norm_num))
    (by linarith [Real.log_two_lt_d9])
  have hfrac :
      (8172884542 / 100000000000 : ℝ) * Real.log 10 ≤ Real.log ((10 ^ 20 : ℝ) / 82845925618302687640) := by
    apply (mul_le_mul_of_nonneg_left h10upper (by norm_num : 0 ≤ (8172884542 / 100000000000 : ℝ))).trans
    apply le_trans _ hw.1
    norm_num [Finset.sum_range_succ]
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
