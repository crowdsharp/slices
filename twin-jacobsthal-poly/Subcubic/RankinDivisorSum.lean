import Subcubic.SelbergPointwiseMajorant
import Subcubic.SievePrimeSets
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Finite squarefree divisor sums and the strict real-cutoff Rankin bound.
These statements are elementary and require no analytic prime input. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem squarefree_rpow_prime_product {n : ℕ} (hn : Squarefree n) (r : ℝ) :
    (n : ℝ)^r = ∏ p ∈ n.primeFactors, (p : ℝ)^r := by
  rw [Real.finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg p),
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem squarefree_rpow_divisor_sum {n : ℕ} (hn : Squarefree n) (r : ℝ) :
    (∑ d ∈ n.divisors, (d : ℝ)^r) =
      ∏ p ∈ n.primeFactors, (1+(p : ℝ)^r) := by
  calc
    _ = ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, (p : ℝ)^r := by
      apply Finset.sum_congr rfl
      intro d hd
      exact squarefree_rpow_prime_product (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)) r
    _ = _ := squarefree_product_divisor_sum _ hn

theorem primeSet_product_primeFactors (P : Set ℕ) (z : ℝ) :
    (primeSetProduct P z).primeFactors = sievePrimeWindow P 0 z := by
  classical
  apply Nat.primeFactors_prod
  intro p hp
  exact (mem_primeWindow.mp (Finset.mem_filter.mp hp).1).1

theorem primeSet_rpow_divisor_sum (P : Set ℕ) (z r : ℝ) :
    (∑ d ∈ (primeSetProduct P z).divisors, (d : ℝ)^r) =
      ∏ p ∈ sievePrimeWindow P 0 z, (1+(p : ℝ)^r) := by
  rw [squarefree_rpow_divisor_sum (primeSet_product_squarefree P z),
    primeSet_product_primeFactors]

theorem rankin_term_gt_one {d D σ : ℝ} (hd : 0 < d) (hdD : d < D) (hσ : 0 < σ) :
    1 < D^σ*d^(-σ) := by
  rw [Real.rpow_neg hd.le, ← div_eq_mul_inv]
  exact (one_lt_div (Real.rpow_pos_of_pos hd σ)).mpr (Real.rpow_lt_rpow hd.le hdD hσ)

theorem rankin_divisor_count_lt {n : ℕ} (hn : n ≠ 0) {D σ : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) :
    (((n.divisors.filter (fun d : ℕ => (d : ℝ)<D)).card : ℕ) : ℝ) <
      D^σ * ∑ d ∈ n.divisors, (d : ℝ)^(-σ) := by
  classical
  let T := n.divisors.filter (fun d : ℕ => (d : ℝ)<D)
  have hone : 1 ∈ T := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, by simpa using hD⟩
  have hterm : ∀ d ∈ T, (1 : ℝ) < D^σ*(d : ℝ)^(-σ) := by
    intro d hd
    obtain ⟨hdn, hdD⟩ := Finset.mem_filter.mp hd
    exact rankin_term_gt_one (by exact_mod_cast Nat.pos_of_mem_divisors hdn) hdD hσ
  calc
    _ = ∑ _d ∈ T, (1 : ℝ) := by simp [T]
    _ < ∑ d ∈ T, D^σ*(d : ℝ)^(-σ) :=
      Finset.sum_lt_sum (fun d hd => (hterm d hd).le) ⟨1, hone, hterm 1 hone⟩
    _ = D^σ * ∑ d ∈ T, (d : ℝ)^(-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) _))
      (Real.rpow_nonneg (by linarith) _)

theorem primeSet_rankin_divisor_count_lt (P : Set ℕ) (z : ℝ) {D σ : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) :
    ((primeSetRemainderDivisors P z D).card : ℝ) <
      D^σ * ∏ p ∈ sievePrimeWindow P 0 z, (1+(p : ℝ)^(-σ)) := by
  have h := rankin_divisor_count_lt (primeSetProduct_pos P z).ne' hD hσ
  rw [primeSet_rpow_divisor_sum] at h
  exact h

end Subcubic
