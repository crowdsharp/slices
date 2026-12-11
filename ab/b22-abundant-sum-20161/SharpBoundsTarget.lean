import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22AbundantSum20161Bound (N₀ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22AbundantSum20161Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b22-abundant-sum-20161/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: every integer `n > N₀` is a sum of two abundant numbers
    (exact optimal `N₀ = 20161`). -/
def B22AbundantSum20161Bound (N₀ : ℝ) : Prop :=
  ∀ n : ℕ, N₀ < (n : ℝ) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      2 * a < (∑ d ∈ a.divisors, d) ∧ 2 * b < (∑ d ∈ b.divisors, d) ∧ a + b = n

open Finset

private theorem sum_prime_power (p k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^k).divisors, d) = ∑ i ∈ range (k+1), p^i := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

private def decomposes (n : ℕ) : Prop := ∃ a b : ℕ, a.Abundant ∧ b.Abundant ∧ a+b=n

private theorem periodic_cover {n r e b : ℕ} (he : e.Abundant) (hb : b.Abundant)
    (hd : e ∣ 264) (hr : n%264=r) (hres : r%e=b%e) (hN : e+b≤n) :
    decomposes n := by
  have hM : b ≡ n [MOD e] := by
    show b%e = n%e
    rw [← Nat.mod_mod_of_dvd n hd,hr,hres]
  have hdiv : e ∣ n-b := (Nat.modEq_iff_dvd' (by omega : b ≤ n)).mp hM
  have hpos := he.pos
  exact ⟨n-b,b,he.of_dvd hdiv (by omega),hb,by omega⟩

private theorem explicit_cover {a b d e : ℕ} (hd : d.Abundant) (he : e.Abundant)
    (hda : d ∣ a) (heb : e ∣ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    decomposes (a+b) :=
  ⟨a,b,hd.of_dvd hda ha,he.of_dvd heb hb,rfl⟩

private theorem abundant_12 : Nat.Abundant 12 := by
  have hs : (∑ x ∈ ((2^2*3^1) : ℕ).divisors, x) = 28 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 3 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^2*3^1):ℕ) = 12 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_18 : Nat.Abundant 18 := by
  have hs : (∑ x ∈ ((2^1*3^2) : ℕ).divisors, x) = 39 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^2))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^1*3^2):ℕ) = 18 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_20 : Nat.Abundant 20 := by
  have hs : (∑ x ∈ ((2^2*5^1) : ℕ).divisors, x) = 42 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^2*5^1):ℕ) = 20 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_24 : Nat.Abundant 24 := by
  have hs : (∑ x ∈ ((2^3*3^1) : ℕ).divisors, x) = 60 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 3 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*3^1):ℕ) = 24 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_30 : Nat.Abundant 30 := by
  have hs : (∑ x ∈ (((2^1*3^1)*5^1) : ℕ).divisors, x) = 72 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (5^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*5^1):ℕ) = 30 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_40 : Nat.Abundant 40 := by
  have hs : (∑ x ∈ ((2^3*5^1) : ℕ).divisors, x) = 90 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*5^1):ℕ) = 40 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_54 : Nat.Abundant 54 := by
  have hs : (∑ x ∈ ((2^1*3^3) : ℕ).divisors, x) = 120 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^3))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 3 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^1*3^3):ℕ) = 54 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_56 : Nat.Abundant 56 := by
  have hs : (∑ x ∈ ((2^3*7^1) : ℕ).divisors, x) = 120 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (7^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*7^1):ℕ) = 56 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_66 : Nat.Abundant 66 := by
  have hs : (∑ x ∈ (((2^1*3^1)*11^1) : ℕ).divisors, x) = 144 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*11^1):ℕ) = 66 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_70 : Nat.Abundant 70 := by
  have hs : (∑ x ∈ (((2^1*5^1)*7^1) : ℕ).divisors, x) = 144 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (5^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*5^1)*7^1):ℕ) = 70 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_80 : Nat.Abundant 80 := by
  have hs : (∑ x ∈ ((2^4*5^1) : ℕ).divisors, x) = 186 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (5^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*5^1):ℕ) = 80 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_88 : Nat.Abundant 88 := by
  have hs : (∑ x ∈ ((2^3*11^1) : ℕ).divisors, x) = 180 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (11^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*11^1):ℕ) = 88 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_90 : Nat.Abundant 90 := by
  have hs : (∑ x ∈ (((2^1*3^2)*5^1) : ℕ).divisors, x) = 234 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^2):ℕ).Coprime (5^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^2))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^2)*5^1):ℕ) = 90 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_104 : Nat.Abundant 104 := by
  have hs : (∑ x ∈ ((2^3*13^1) : ℕ).divisors, x) = 210 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (13^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*13^1):ℕ) = 104 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_114 : Nat.Abundant 114 := by
  have hs : (∑ x ∈ (((2^1*3^1)*19^1) : ℕ).divisors, x) = 240 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (19^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 19 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*19^1):ℕ) = 114 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_132 : Nat.Abundant 132 := by
  have hs : (∑ x ∈ (((2^2*3^1)*11^1) : ℕ).divisors, x) = 336 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^2*3^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^2*3^1)*11^1):ℕ) = 132 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_138 : Nat.Abundant 138 := by
  have hs : (∑ x ∈ (((2^1*3^1)*23^1) : ℕ).divisors, x) = 288 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (23^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 23 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*23^1):ℕ) = 138 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_140 : Nat.Abundant 140 := by
  have hs : (∑ x ∈ (((2^2*5^1)*7^1) : ℕ).divisors, x) = 336 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^2*5^1)*7^1):ℕ) = 140 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_150 : Nat.Abundant 150 := by
  have hs : (∑ x ∈ (((2^1*3^1)*5^2) : ℕ).divisors, x) = 372 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (5^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 5 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*5^2):ℕ) = 150 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_176 : Nat.Abundant 176 := by
  have hs : (∑ x ∈ ((2^4*11^1) : ℕ).divisors, x) = 372 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (11^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*11^1):ℕ) = 176 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_186 : Nat.Abundant 186 := by
  have hs : (∑ x ∈ (((2^1*3^1)*31^1) : ℕ).divisors, x) = 384 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^1):ℕ).Coprime (31^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^1))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 1 (by norm_num), sum_prime_power 31 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^1)*31^1):ℕ) = 186 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_200 : Nat.Abundant 200 := by
  have hs : (∑ x ∈ ((2^3*5^2) : ℕ).divisors, x) = 465 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (5^2))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 5 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^3*5^2):ℕ) = 200 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_270 : Nat.Abundant 270 := by
  have hs : (∑ x ∈ (((2^1*3^3)*5^1) : ℕ).divisors, x) = 720 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^1*3^3):ℕ).Coprime (5^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^1:ℕ).Coprime (3^3))]
    rw [sum_prime_power 2 1 (by norm_num), sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^1*3^3)*5^1):ℕ) = 270 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_272 : Nat.Abundant 272 := by
  have hs : (∑ x ∈ ((2^4*17^1) : ℕ).divisors, x) = 558 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (17^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 17 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*17^1):ℕ) = 272 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_304 : Nat.Abundant 304 := by
  have hs : (∑ x ∈ ((2^4*19^1) : ℕ).divisors, x) = 620 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (19^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 19 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*19^1):ℕ) = 304 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_368 : Nat.Abundant 368 := by
  have hs : (∑ x ∈ ((2^4*23^1) : ℕ).divisors, x) = 744 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (23^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 23 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*23^1):ℕ) = 368 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_464 : Nat.Abundant 464 := by
  have hs : (∑ x ∈ ((2^4*29^1) : ℕ).divisors, x) = 930 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^4:ℕ).Coprime (29^1))]
    rw [sum_prime_power 2 4 (by norm_num), sum_prime_power 29 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^4*29^1):ℕ) = 464 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_572 : Nat.Abundant 572 := by
  have hs : (∑ x ∈ (((2^2*11^1)*13^1) : ℕ).divisors, x) = 1176 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^2*11^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (11^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 11 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^2*11^1)*13^1):ℕ) = 572 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_945 : Nat.Abundant 945 := by
  have hs : (∑ x ∈ (((3^3*5^1)*7^1) : ℕ).divisors, x) = 1920 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^3*5^1)*7^1):ℕ) = 945 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_1376 : Nat.Abundant 1376 := by
  have hs : (∑ x ∈ ((2^5*43^1) : ℕ).divisors, x) = 2772 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^5:ℕ).Coprime (43^1))]
    rw [sum_prime_power 2 5 (by norm_num), sum_prime_power 43 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^5*43^1):ℕ) = 1376 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_1504 : Nat.Abundant 1504 := by
  have hs : (∑ x ∈ ((2^5*47^1) : ℕ).divisors, x) = 3024 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^5:ℕ).Coprime (47^1))]
    rw [sum_prime_power 2 5 (by norm_num), sum_prime_power 47 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^5*47^1):ℕ) = 1504 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_1575 : Nat.Abundant 1575 := by
  have hs : (∑ x ∈ (((3^2*5^2)*7^1) : ℕ).divisors, x) = 3224 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^2*5^2)*7^1):ℕ) = 1575 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_1652 : Nat.Abundant 1652 := by
  have hs : (∑ x ∈ (((2^2*7^1)*59^1) : ℕ).divisors, x) = 3360 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^2*7^1):ℕ).Coprime (59^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^2:ℕ).Coprime (7^1))]
    rw [sum_prime_power 2 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 59 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^2*7^1)*59^1):ℕ) = 1652 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_2205 : Nat.Abundant 2205 := by
  have hs : (∑ x ∈ (((3^2*5^1)*7^2) : ℕ).divisors, x) = 4446 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^2*5^1)*7^2):ℕ) = 2205 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_2835 : Nat.Abundant 2835 := by
  have hs : (∑ x ∈ (((3^4*5^1)*7^1) : ℕ).divisors, x) = 5808 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^4*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^4:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 4 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^4*5^1)*7^1):ℕ) = 2835 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_3465 : Nat.Abundant 3465 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*11^1) : ℕ).divisors, x) = 7488 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*11^1):ℕ) = 3465 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_4095 : Nat.Abundant 4095 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*13^1) : ℕ).divisors, x) = 8736 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*13^1):ℕ) = 4095 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_4725 : Nat.Abundant 4725 := by
  have hs : (∑ x ∈ (((3^3*5^2)*7^1) : ℕ).divisors, x) = 9920 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^3*5^2)*7^1):ℕ) = 4725 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_5312 : Nat.Abundant 5312 := by
  have hs : (∑ x ∈ ((2^6*83^1) : ℕ).divisors, x) = 10668 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^6:ℕ).Coprime (83^1))]
    rw [sum_prime_power 2 6 (by norm_num), sum_prime_power 83 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^6*83^1):ℕ) = 5312 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_5355 : Nat.Abundant 5355 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*17^1) : ℕ).divisors, x) = 11232 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (17^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 17 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*17^1):ℕ) = 5355 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_5775 : Nat.Abundant 5775 := by
  have hs : (∑ x ∈ ((((3^1*5^2)*7^1)*11^1) : ℕ).divisors, x) = 11904 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^1*5^2)*7^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^1*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^1:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 1 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^1*5^2)*7^1)*11^1):ℕ) = 5775 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_5985 : Nat.Abundant 5985 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*19^1) : ℕ).divisors, x) = 12480 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (19^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 19 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*19^1):ℕ) = 5985 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_6435 : Nat.Abundant 6435 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*11^1)*13^1) : ℕ).divisors, x) = 13104 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*11^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 11 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*11^1)*13^1):ℕ) = 6435 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_6592 : Nat.Abundant 6592 := by
  have hs : (∑ x ∈ ((2^6*103^1) : ℕ).divisors, x) = 13208 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^6:ℕ).Coprime (103^1))]
    rw [sum_prime_power 2 6 (by norm_num), sum_prime_power 103 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((2^6*103^1):ℕ) = 6592 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_6615 : Nat.Abundant 6615 := by
  have hs : (∑ x ∈ (((3^3*5^1)*7^2) : ℕ).divisors, x) = 13680 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^1):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^3*5^1)*7^2):ℕ) = 6615 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_6825 : Nat.Abundant 6825 := by
  have hs : (∑ x ∈ ((((3^1*5^2)*7^1)*13^1) : ℕ).divisors, x) = 13888 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^1*5^2)*7^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^1*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^1:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 1 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^1*5^2)*7^1)*13^1):ℕ) = 6825 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_7245 : Nat.Abundant 7245 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*23^1) : ℕ).divisors, x) = 14976 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (23^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 23 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*23^1):ℕ) = 7245 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_7875 : Nat.Abundant 7875 := by
  have hs : (∑ x ∈ (((3^2*5^3)*7^1) : ℕ).divisors, x) = 16224 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^3):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^3))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 3 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^2*5^3)*7^1):ℕ) = 7875 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_8085 : Nat.Abundant 8085 := by
  have hs : (∑ x ∈ ((((3^1*5^1)*7^2)*11^1) : ℕ).divisors, x) = 16416 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^1*5^1)*7^2):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^1*5^1):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^1:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 1 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 2 (by norm_num), sum_prime_power 11 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^1*5^1)*7^2)*11^1):ℕ) = 8085 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_8415 : Nat.Abundant 8415 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*11^1)*17^1) : ℕ).divisors, x) = 16848 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*11^1):ℕ).Coprime (17^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (11^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 11 1 (by norm_num), sum_prime_power 17 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*11^1)*17^1):ℕ) = 8415 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_8505 : Nat.Abundant 8505 := by
  have hs : (∑ x ∈ (((3^5*5^1)*7^1) : ℕ).divisors, x) = 17472 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^5*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^5:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 5 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^5*5^1)*7^1):ℕ) = 8505 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_8925 : Nat.Abundant 8925 := by
  have hs : (∑ x ∈ ((((3^1*5^2)*7^1)*17^1) : ℕ).divisors, x) = 17856 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^1*5^2)*7^1):ℕ).Coprime (17^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^1*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^1:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 1 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 17 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^1*5^2)*7^1)*17^1):ℕ) = 8925 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_9135 : Nat.Abundant 9135 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*29^1) : ℕ).divisors, x) = 18720 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (29^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 29 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*29^1):ℕ) = 9135 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_9555 : Nat.Abundant 9555 := by
  have hs : (∑ x ∈ ((((3^1*5^1)*7^2)*13^1) : ℕ).divisors, x) = 19152 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^1*5^1)*7^2):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^1*5^1):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^1:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 1 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 2 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^1*5^1)*7^2)*13^1):ℕ) = 9555 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_9765 : Nat.Abundant 9765 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*31^1) : ℕ).divisors, x) = 19968 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (31^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 31 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*31^1):ℕ) = 9765 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_11025 : Nat.Abundant 11025 := by
  have hs : (∑ x ∈ (((3^2*5^2)*7^2) : ℕ).divisors, x) = 22971 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^2):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^2*5^2)*7^2):ℕ) = 11025 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_11655 : Nat.Abundant 11655 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*37^1) : ℕ).divisors, x) = 23712 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (37^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 37 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*37^1):ℕ) = 11655 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_12285 : Nat.Abundant 12285 := by
  have hs : (∑ x ∈ ((((3^3*5^1)*7^1)*13^1) : ℕ).divisors, x) = 26880 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^3*5^1)*7^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^3*5^1)*7^1)*13^1):ℕ) = 12285 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_12915 : Nat.Abundant 12915 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*41^1) : ℕ).divisors, x) = 26208 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (41^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 41 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*41^1):ℕ) = 12915 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_13545 : Nat.Abundant 13545 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*43^1) : ℕ).divisors, x) = 27456 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (43^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 43 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*43^1):ℕ) = 13545 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_14175 : Nat.Abundant 14175 := by
  have hs : (∑ x ∈ (((3^4*5^2)*7^1) : ℕ).divisors, x) = 30008 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^4*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^4:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 4 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^4*5^2)*7^1):ℕ) = 14175 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_14552 : Nat.Abundant 14552 := by
  have hs : (∑ x ∈ (((2^3*17^1)*107^1) : ℕ).divisors, x) = 29160 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((2^3*17^1):ℕ).Coprime (107^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (2^3:ℕ).Coprime (17^1))]
    rw [sum_prime_power 2 3 (by norm_num), sum_prime_power 17 1 (by norm_num), sum_prime_power 107 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((2^3*17^1)*107^1):ℕ) = 14552 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_14805 : Nat.Abundant 14805 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*47^1) : ℕ).divisors, x) = 29952 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (47^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 47 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*47^1):ℕ) = 14805 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_15435 : Nat.Abundant 15435 := by
  have hs : (∑ x ∈ (((3^2*5^1)*7^3) : ℕ).divisors, x) = 31200 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^3))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 3 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^2*5^1)*7^3):ℕ) = 15435 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_16695 : Nat.Abundant 16695 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*53^1) : ℕ).divisors, x) = 33696 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (53^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 53 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*53^1):ℕ) = 16695 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_17955 : Nat.Abundant 17955 := by
  have hs : (∑ x ∈ ((((3^3*5^1)*7^1)*19^1) : ℕ).divisors, x) = 38400 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^3*5^1)*7^1):ℕ).Coprime (19^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 19 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^3*5^1)*7^1)*19^1):ℕ) = 17955 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_18585 : Nat.Abundant 18585 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*59^1) : ℕ).divisors, x) = 37440 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (59^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 59 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*59^1):ℕ) = 18585 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_19215 : Nat.Abundant 19215 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*61^1) : ℕ).divisors, x) = 38688 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (61^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 61 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*61^1):ℕ) = 19215 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_19845 : Nat.Abundant 19845 := by
  have hs : (∑ x ∈ (((3^4*5^1)*7^2) : ℕ).divisors, x) = 41382 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^4*5^1):ℕ).Coprime (7^2))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^4:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 4 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^4*5^1)*7^2):ℕ) = 19845 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_20475 : Nat.Abundant 20475 := by
  have hs : (∑ x ∈ ((((3^2*5^2)*7^1)*13^1) : ℕ).divisors, x) = 45136 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^2)*7^1):ℕ).Coprime (13^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 13 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^2)*7^1)*13^1):ℕ) = 20475 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_21105 : Nat.Abundant 21105 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*67^1) : ℕ).divisors, x) = 42432 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (67^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 67 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*67^1):ℕ) = 21105 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_21735 : Nat.Abundant 21735 := by
  have hs : (∑ x ∈ ((((3^3*5^1)*7^1)*23^1) : ℕ).divisors, x) = 46080 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^3*5^1)*7^1):ℕ).Coprime (23^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 23 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^3*5^1)*7^1)*23^1):ℕ) = 21735 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_22365 : Nat.Abundant 22365 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*71^1) : ℕ).divisors, x) = 44928 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (71^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 71 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*71^1):ℕ) = 22365 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_22995 : Nat.Abundant 22995 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*73^1) : ℕ).divisors, x) = 46176 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (73^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 73 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*73^1):ℕ) = 22995 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_23625 : Nat.Abundant 23625 := by
  have hs : (∑ x ∈ (((3^3*5^3)*7^1) : ℕ).divisors, x) = 49920 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^3*5^3):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^3:ℕ).Coprime (5^3))]
    rw [sum_prime_power 3 3 (by norm_num), sum_prime_power 5 3 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^3*5^3)*7^1):ℕ) = 23625 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_24885 : Nat.Abundant 24885 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*79^1) : ℕ).divisors, x) = 49920 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (79^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 79 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*79^1):ℕ) = 24885 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_25515 : Nat.Abundant 25515 := by
  have hs : (∑ x ∈ (((3^6*5^1)*7^1) : ℕ).divisors, x) = 52464 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^6*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^6:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 6 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show (((3^6*5^1)*7^1):ℕ) = 25515 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_26145 : Nat.Abundant 26145 := by
  have hs : (∑ x ∈ ((((3^2*5^1)*7^1)*83^1) : ℕ).divisors, x) = 52416 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^1)*7^1):ℕ).Coprime (83^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^1):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^1))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 1 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 83 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^1)*7^1)*83^1):ℕ) = 26145 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem abundant_26775 : Nat.Abundant 26775 := by
  have hs : (∑ x ∈ ((((3^2*5^2)*7^1)*17^1) : ℕ).divisors, x) = 58032 := by
    rw [Nat.Coprime.sum_divisors_mul (by decide : (((3^2*5^2)*7^1):ℕ).Coprime (17^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : ((3^2*5^2):ℕ).Coprime (7^1))]
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^2:ℕ).Coprime (5^2))]
    rw [sum_prime_power 3 2 (by norm_num), sum_prime_power 5 2 (by norm_num), sum_prime_power 7 1 (by norm_num), sum_prime_power 17 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show ((((3^2*5^2)*7^1)*17^1):ℕ) = 26775 by decide] at hs
  exact Nat.abundant_iff_sum_divisors.mpr (by rw [hs] <;> decide)

private theorem cover_block_0 (q r : ℕ) (hr0 : 0≤r) (hr1 : r<16)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5985 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_90 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_2205 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_14175 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6435 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · by_cases h : 22453≤264*q+13
    · exact periodic_cover abundant_88 abundant_22365 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤84 := by omega
      interval_cases q
      · exact explicit_cover (a := 3016) (b := 17325) abundant_104 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 760) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7245) (b := 13624) abundant_7245 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1288) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8085) (b := 13312) abundant_8085 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 13156) abundant_945 abundant_572
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20980) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7384) (b := 14805) abundant_104 abundant_14805
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_66 abundant_80 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_16 (q r : ℕ) (hr0 : 16≤r) (hr1 : r<32)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_18585 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_2835 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · by_cases h : 26863≤264*q+23
    · exact periodic_cover abundant_88 abundant_26775 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤101 := by omega
      interval_cases q
      · exact explicit_cover (a := 7436) (b := 12915) abundant_572 abundant_12915
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 770) (b := 19845) abundant_70 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1664) (b := 19215) abundant_104 abundant_19215
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6968) (b := 14175) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9135) (b := 12272) abundant_9135 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 17576) abundant_4095 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 200) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 464) (b := 21735) abundant_464 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 728) (b := 21735) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5775) (b := 16952) abundant_5775 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11336) (b := 11655) abundant_104 abundant_11655
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1520) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1575) (b := 21944) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 17168) abundant_945 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 19952) abundant_4095 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2576) (b := 21735) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 21740) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9135) (b := 15704) abundant_9135 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 21008) abundant_4095 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8415) (b := 16952) abundant_8415 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 24255) abundant_1376 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 380) (b := 25515) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4424) (b := 21735) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11655) (b := 14768) abundant_11655 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 20072) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_11025 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_114 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_7245 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_19215 (by decide) hmod (by decide) (by omega)

private theorem cover_block_32 (q r : ℕ) (hr0 : 32≤r) (hr1 : r<48)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_15435 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8925 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_104 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · by_cases h : 23713≤264*q+41
    · exact periodic_cover abundant_88 abundant_23625 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤89 := by omega
      interval_cases q
      · exact explicit_cover (a := 5985) (b := 14384) abundant_5985 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 17168) abundant_3465 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 19952) abundant_945 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20216) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20480) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5985) (b := 15704) abundant_5985 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21008) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2912) (b := 19305) abundant_56 abundant_6435
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 21105) abundant_1376 abundant_21105
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21800) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 22064) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 14768) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 20072) abundant_3465 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_7875 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_4095 (by decide) hmod (by decide) (by omega)

private theorem cover_block_48 (q r : ℕ) (hr0 : 48≤r) (hr1 : r<64)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6825 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_138 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_12285 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5775 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · by_cases h : 20563≤264*q+59
    · exact periodic_cover abundant_88 abundant_20475 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤77 := by omega
      interval_cases q
      · exact explicit_cover (a := 2432) (b := 17955) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_4725 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_150 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_64 (q r : ℕ) (hr0 : 64≤r) (hr1 : r<80)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_12915 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9135 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · by_cases h : 21193≤264*q+73
    · exact periodic_cover abundant_88 abundant_21105 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤79 := by omega
      interval_cases q
      · exact explicit_cover (a := 945) (b := 19456) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 820) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4864) (b := 16065) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_66 abundant_140 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8085 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_80 (q r : ℕ) (hr0 : 80≤r) (hr1 : r<96)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · by_cases h : 25603≤264*q+83
    · exact periodic_cover abundant_88 abundant_25515 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤96 := by omega
      interval_cases q
      · exact explicit_cover (a := 2835) (b := 17576) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2720) (b := 17955) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 464) (b := 20475) abundant_464 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18368) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6032) (b := 15435) abundant_104 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 11336) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 260) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7875) (b := 14384) abundant_1575 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5355) (b := 17168) abundant_5355 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 19952) abundant_945 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 20216) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1580) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7875) (b := 15704) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 21008) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9555) (b := 14552) abundant_9555 abundant_14552
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6435) (b := 17936) abundant_6435 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 21800) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 22064) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 14768) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5355) (b := 20072) abundant_5355 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9765 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5985 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_17955 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_14175 (by decide) hmod (by decide) (by omega)

private theorem cover_block_96 (q r : ℕ) (hr0 : 96≤r) (hr1 : r<112)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · by_cases h : 26233≤264*q+97
    · exact periodic_cover abundant_88 abundant_26145 (by decide) hmod (by decide) h
    · have hq0 : 77≤q := by omega
      have hq1 : q≤98 := by omega
      interval_cases q
      · exact explicit_cover (a := 580) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4624) (b := 16065) abundant_272 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4888) (b := 16065) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20272) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5985) (b := 15496) abundant_5985 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20800) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9724) (b := 12285) abundant_572 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11025) (b := 11248) abundant_1575 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3952) (b := 18585) abundant_104 abundant_18585
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9256) (b := 13545) abundant_104 abundant_13545
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 22120) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 19864) abundant_3465 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 20128) abundant_3465 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 21105) abundant_1376 abundant_21105
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4816) (b := 19305) abundant_56 abundant_6435
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 760) (b := 23625) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11025) (b := 13624) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 23968) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 24232) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 12285) (b := 13156) abundant_945 abundant_572
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 24760) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 25024) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_88 abundant_186 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · by_cases h : 22453≤264*q+101
    · exact periodic_cover abundant_88 abundant_22365 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤84 := by omega
      interval_cases q
      · exact explicit_cover (a := 320) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 15704) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5888) (b := 14805) abundant_368 abundant_14805
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1652) (b := 19305) abundant_1652 abundant_6435
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 19845) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20540) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1904) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9728) (b := 12285) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2432) (b := 19845) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6615 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_2835 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_14805 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_176 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_112 (q r : ℕ) (hr0 : 112≤r) (hr1 : r<128)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_11025 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · by_cases h : 23083≤264*q+115
    · exact periodic_cover abundant_88 abundant_22995 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤86 := by omega
      interval_cases q
      · exact explicit_cover (a := 9555) (b := 10624) abundant_9555 abundant_5312
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5355) (b := 15088) abundant_5355 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 17955) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3016) (b := 17955) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18400) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7875) (b := 13624) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18928) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6592) (b := 15435) abundant_6592 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 19456) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 820) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4864) (b := 17955) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_19215 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_3465 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_56 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8925 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_11655 (by decide) hmod (by decide) (by omega)

private theorem cover_block_128 (q r : ℕ) (hr0 : 128≤r) (hr1 : r<144)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_7875 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_19845 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_200 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6825 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9555 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5775 (by decide) hmod (by decide) (by omega)

private theorem cover_block_144 (q r : ℕ) (hr0 : 144≤r) (hr1 : r<160)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8505 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_80 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_4725 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_16695 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_12915 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · by_cases h : 24973≤264*q+157
    · exact periodic_cover abundant_88 abundant_24885 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤93 := by omega
      interval_cases q
      · exact explicit_cover (a := 4725) (b := 15496) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 640) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8464) (b := 12285) abundant_368 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9765) (b := 11248) abundant_9765 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3952) (b := 17325) abundant_104 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9256) (b := 12285) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 70) (b := 21735) abundant_70 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2205) (b := 19864) abundant_2205 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2205) (b := 20128) abundant_2205 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 19845) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3016) (b := 19845) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 22180) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9765) (b := 13624) abundant_9765 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3808) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2205) (b := 21712) abundant_2205 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 19456) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 820) (b := 23625) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4864) (b := 19845) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_88 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_160 (q r : ℕ) (hr0 : 160≤r) (hr1 : r<176)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · by_cases h : 21193≤264*q+161
    · exact periodic_cover abundant_88 abundant_21105 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤79 := by omega
      interval_cases q
      · exact explicit_cover (a := 380) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 19544) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9728) (b := 11025) abundant_304 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20072) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5355 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_13545 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_104 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9765 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · by_cases h : 21823≤264*q+175
    · exact periodic_cover abundant_88 abundant_21735 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤81 := by omega
      interval_cases q
      · exact explicit_cover (a := 6615) (b := 13624) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6328) (b := 14175) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6592) (b := 14175) abundant_6592 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 14416) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18460) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7384) (b := 14175) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)

private theorem cover_block_176 (q r : ℕ) (hr0 : 176≤r) (hr1 : r<192)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_17955 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_2205 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_270 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · by_cases h : 26233≤264*q+185
    · exact periodic_cover abundant_88 abundant_26145 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤98 := by omega
      interval_cases q
      · exact explicit_cover (a := 1664) (b := 18585) abundant_104 abundant_18585
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6968) (b := 13545) abundant_104 abundant_13545
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 12272) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 17576) abundant_3465 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20360) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5504) (b := 16065) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20888) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6032) (b := 16065) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11025) (b := 11336) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21680) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21944) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10868) (b := 12285) abundant_572 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 19952) abundant_3465 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 56) (b := 23625) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 320) (b := 23625) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 15704) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3465) (b := 21008) abundant_3465 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5432) (b := 19305) abundant_56 abundant_6435
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 23625) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 24320) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 24584) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9728) (b := 16065) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2432) (b := 23625) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6435 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_6615 (by decide) hmod (by decide) (by omega)

private theorem cover_block_192 (q r : ℕ) (hr0 : 192≤r) (hr1 : r<208)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_18585 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_14805 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · by_cases h : 26863≤264*q+199
    · exact periodic_cover abundant_88 abundant_26775 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤100 := by omega
      interval_cases q
      · exact explicit_cover (a := 9135) (b := 11128) abundant_9135 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 16432) abundant_4095 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8415) (b := 12376) abundant_8415 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18220) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4624) (b := 16695) abundant_272 abundant_16695
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5775) (b := 15808) abundant_5775 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 112) (b := 21735) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 15496) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 640) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8464) (b := 14175) abundant_368 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 11248) (b := 11655) abundant_304 abundant_11655
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3952) (b := 19215) abundant_104 abundant_19215
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9256) (b := 14175) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 70) (b := 23625) abundant_70 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 19864) abundant_4095 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4095) (b := 20128) abundant_4095 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 21735) abundant_1376 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3016) (b := 21735) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 22180) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5775) (b := 19504) abundant_5775 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3808) (b := 21735) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1575) (b := 24232) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 19456) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 820) (b := 25515) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4864) (b := 21735) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · by_cases h : 23083≤264*q+203
    · exact periodic_cover abundant_88 abundant_22995 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤86 := by omega
      interval_cases q
      · exact explicit_cover (a := 6435) (b := 13832) abundant_6435 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2576) (b := 17955) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 17960) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18224) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5888) (b := 15435) abundant_368 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9555) (b := 12032) abundant_9555 abundant_1504
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 20475) abundant_1376 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 380) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 19544) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7875) (b := 14768) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 20072) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_7245 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_30 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_208 (q r : ℕ) (hr0 : 208≤r) (hr1 : r<224)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_3465 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_15435 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_11655 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · by_cases h : 23713≤264*q+217
    · exact periodic_cover abundant_88 abundant_23625 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤88 := by omega
      interval_cases q
      · exact explicit_cover (a := 8505) (b := 11776) abundant_945 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 700) (b := 19845) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 19864) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20128) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 18585) abundant_1376 abundant_18585
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2296) (b := 19305) abundant_56 abundant_6435
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20920) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 13624) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21448) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21712) abundant_945 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8505) (b := 14416) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 22240) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7384) (b := 16065) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_66 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_19845 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_4095 (by decide) hmod (by decide) (by omega)

private theorem cover_block_224 (q r : ℕ) (hr0 : 224≤r) (hr1 : r<240)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9555 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_12285 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_54 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8505 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · by_cases h : 20563≤264*q+235
    · exact periodic_cover abundant_88 abundant_20475 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤76 := by omega
      interval_cases q
      · exact explicit_cover (a := 4864) (b := 15435) abundant_304 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_16695 (by decide) hmod (by decide) (by omega)

private theorem cover_block_240 (q r : ℕ) (hr0 : 240≤r) (hr1 : r<256)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_66 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · by_cases h : 24973≤264*q+245
    · exact periodic_cover abundant_88 abundant_24885 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤93 := by omega
      interval_cases q
      · exact explicit_cover (a := 464) (b := 19845) abundant_464 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 728) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 16112) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8816) (b := 12285) abundant_304 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 20420) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7245) (b := 14384) abundant_7245 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 17168) abundant_945 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2205) (b := 19952) abundant_2205 abundant_464
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2576) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 945) (b := 21740) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 18224) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5888) (b := 17325) abundant_368 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 8085) (b := 15392) abundant_8085 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 22365) abundant_1376 abundant_22365
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 380) (b := 23625) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4424) (b := 19845) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 9765) (b := 14768) abundant_9765 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 4725) (b := 20072) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_9135 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_5355 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_12 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_8085 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_66 abundant_56 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_1575 (by decide) hmod (by decide) (by omega)

private theorem cover_block_256 (q r : ℕ) (hr0 : 256≤r) (hr1 : r<264)
    (hn : 20162≤264*q+r) : decomposes (264*q+r) := by
  have hmod : (264*q+r)%264=r := by omega
  interval_cases r
  · exact periodic_cover abundant_12 abundant_40 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_88 abundant_13545 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_18 (by decide) hmod (by decide) (by omega)
  · by_cases h : 25603≤264*q+259
    · exact periodic_cover abundant_88 abundant_25515 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤95 := by omega
      interval_cases q
      · exact explicit_cover (a := 4888) (b := 15435) abundant_104 abundant_2205
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2632) (b := 17955) abundant_56 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 5355) (b := 15496) abundant_5355 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18280) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18544) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 11248) abundant_945 abundant_304
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3952) (b := 17955) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 11776) abundant_945 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 700) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 19864) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 20128) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2752) (b := 20475) abundant_1376 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 3016) (b := 20475) abundant_104 abundant_1575
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2020) (b := 21735) abundant_20 abundant_945
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 13624) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 21448) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 21712) abundant_945 abundant_368
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 10395) (b := 14416) abundant_945 abundant_272
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 22240) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 7384) (b := 17955) abundant_104 abundant_945
          (by decide) (by decide) (by decide) (by decide)
  · exact periodic_cover abundant_12 abundant_20 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_945 (by decide) hmod (by decide) (by omega)
  · exact periodic_cover abundant_12 abundant_70 (by decide) hmod (by decide) (by omega)
  · by_cases h : 21823≤264*q+263
    · exact periodic_cover abundant_88 abundant_21735 (by decide) hmod (by decide) h
    · have hq0 : 76≤q := by omega
      have hq1 : q≤81 := by omega
      interval_cases q
      · exact explicit_cover (a := 5775) (b := 14552) abundant_5775 abundant_14552
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1376) (b := 19215) abundant_1376 abundant_19215
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 2835) (b := 18020) abundant_945 abundant_20
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 14504) abundant_945 abundant_56
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 6615) (b := 14768) abundant_945 abundant_104
          (by decide) (by decide) (by decide) (by decide)
      · exact explicit_cover (a := 1575) (b := 20072) abundant_1575 abundant_104
          (by decide) (by decide) (by decide) (by decide)

private theorem abundant_decomposition (n : ℕ) (hn : 20162≤n) : decomposes n := by
  let r := n%264
  let q := n/264
  have h : 264*q+r=n := Nat.div_add_mod n 264
  have hr : r<264 := Nat.mod_lt _ (by decide)
  rw [← h] at hn ⊢
  by_cases h16 : r < 16
  · exact cover_block_0 q r (by omega) h16 hn
  by_cases h32 : r < 32
  · exact cover_block_16 q r (by omega) h32 hn
  by_cases h48 : r < 48
  · exact cover_block_32 q r (by omega) h48 hn
  by_cases h64 : r < 64
  · exact cover_block_48 q r (by omega) h64 hn
  by_cases h80 : r < 80
  · exact cover_block_64 q r (by omega) h80 hn
  by_cases h96 : r < 96
  · exact cover_block_80 q r (by omega) h96 hn
  by_cases h112 : r < 112
  · exact cover_block_96 q r (by omega) h112 hn
  by_cases h128 : r < 128
  · exact cover_block_112 q r (by omega) h128 hn
  by_cases h144 : r < 144
  · exact cover_block_128 q r (by omega) h144 hn
  by_cases h160 : r < 160
  · exact cover_block_144 q r (by omega) h160 hn
  by_cases h176 : r < 176
  · exact cover_block_160 q r (by omega) h176 hn
  by_cases h192 : r < 192
  · exact cover_block_176 q r (by omega) h192 hn
  by_cases h208 : r < 208
  · exact cover_block_192 q r (by omega) h208 hn
  by_cases h224 : r < 224
  · exact cover_block_208 q r (by omega) h224 hn
  by_cases h240 : r < 240
  · exact cover_block_224 q r (by omega) h240 hn
  by_cases h256 : r < 256
  · exact cover_block_240 q r (by omega) h256 hn
  exact cover_block_256 q r (by omega) hr hn

theorem target_bound : B22AbundantSum20161Bound (20161) := by
  intro n hn
  have hn' : 20161 < n := by exact_mod_cast hn
  obtain ⟨a,b,ha,hb,hab⟩ := abundant_decomposition n (by omega)
  exact ⟨a,b,ha.pos,hb.pos,Nat.abundant_iff_sum_divisors.mp ha,
    Nat.abundant_iff_sum_divisors.mp hb,hab⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
