import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b28-thabit-amicable-9363584/ (exclude .lake/) -/


namespace SharpBounds

/-- Number `C` of certified exponents `n ≥ 2` for which Thābit ibn Qurra's rule `p = 3·2^{n-1}-1`,
    `q = 3·2^n-1`, `r = 9·2^{2n-1}-1` produces a valid amicable pair `(2^n pq, 2^n r)`
    (`C = 3` for `n ∈ {2, 4, 7}`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, C ≤ (S.card : ℝ) ∧
    ∀ n ∈ S, 2 ≤ n ∧
      let p := 3 * 2 ^ (n - 1) - 1
      let q := 3 * 2 ^ n - 1
      let r := 9 * 2 ^ (2 * n - 1) - 1
      let A := 2 ^ n * p * q
      let B := 2 ^ n * r
      Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ A ≠ B ∧
      (∑ d ∈ A.divisors, d) = A + B ∧ (∑ d ∈ B.divisors, d) = A + B

open Finset ArithmeticFunction

private theorem sigma_two_pow (n : ℕ) :
    (∑ d ∈ ((2:ℕ)^n).divisors,d) = ∑ i ∈ range (n+1),(2:ℕ)^i := by
  rw [← sigma_one_apply, sigma_one_apply_prime_pow Nat.prime_two]

private theorem sigma_prime (p : ℕ) (hp : p.Prime) : (∑ d ∈ p.divisors,d) = 1+p := by
  rw [hp.divisors, sum_insert (by simpa only [mem_singleton] using hp.ne_one.symm),
    sum_singleton]

private theorem amicable_numbers_cert (n p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpC : (2^n : ℕ).Coprime p) (hqC : ((2^n)*p : ℕ).Coprime q)
    (hrC : (2^n : ℕ).Coprime r)
    (hA : (∑ i ∈ range (n+1),(2:ℕ)^i)*(1+p)*(1+q) = 2^n*p*q+2^n*r)
    (hB : (∑ i ∈ range (n+1),(2:ℕ)^i)*(1+r) = 2^n*p*q+2^n*r) :
    (∑ d ∈ ((2:ℕ)^n*p*q).divisors,d) = 2^n*p*q+2^n*r ∧
    (∑ d ∈ ((2:ℕ)^n*r).divisors,d) = 2^n*p*q+2^n*r := by
  constructor
  · rw [hqC.sum_divisors_mul, hpC.sum_divisors_mul, sigma_two_pow, sigma_prime p hp,
      sigma_prime q hq, hA]
  · rw [hrC.sum_divisors_mul, sigma_two_pow,sigma_prime r hr,hB]

theorem target_bound : target_pred (3) := by
  refine ⟨{2,4,7}, ?_, ?_⟩
  · rw [show ({2,4,7}:Finset ℕ).card = 3 by decide]
    norm_num
  · intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · refine ⟨by decide,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      exact amicable_numbers_cert 2 5 11 71 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide)
        (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
    · refine ⟨by decide,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      exact amicable_numbers_cert 4 23 47 1151 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide)
        (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
    · refine ⟨by decide,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      exact amicable_numbers_cert 7 191 383 73727 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide)
        (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
