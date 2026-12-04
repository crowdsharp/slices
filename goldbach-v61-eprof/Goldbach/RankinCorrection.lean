import Goldbach.RankinSeries

/-! The positive-coefficient Taylor correction and the code's tail24 budget.
This is a finite analytic estimate, independent of the prime-distribution input. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries

def correctionCoefficient (P : Finset ℕ) (a y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ p ∈ P, a p*(y p)^k)-2/(k : ℝ)

def correctionPolynomial (P : Finset ℕ) (a y : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 23, max (correctionCoefficient P a y (k+1)) 0*expTerm X (k+1)

def weightedExp (P : Finset ℕ) (a y : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ P, a p*(Real.exp (y p*x)-1)

theorem expTerm_mul (x y : ℝ) (n : ℕ) :
    expTerm (y*x) n = y^n*expTerm x n := by
  simp only [expTerm, mul_pow]
  ring

theorem weighted_taylor_identity (P : Finset ℕ) (a y : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∑ p ∈ P, a p*(∑ k ∈ Finset.range n, expTerm (y p*x) (k+1))) =
      ∑ k ∈ Finset.range n, (∑ p ∈ P, a p*(y p)^(k+1))*expTerm x (k+1) := by
  simp_rw [Finset.mul_sum, expTerm_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem weighted_exp_upper {P : Finset ℕ} {a y : ℕ → ℝ}
    (ha : ∀ p ∈ P, 0 ≤ a p) (hy : ∀ p ∈ P, 0 ≤ y p ∧ y p ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    weightedExp P a y x ≤
      (∑ k ∈ Finset.range 23, (∑ p ∈ P, a p*(y p)^(k+1))*expTerm x (k+1)) +
        2*(∑ p ∈ P, a p)*expTerm x 24 := by
  have hpoint : ∀ p ∈ P, Real.exp (y p*x)-1 ≤
      (∑ k ∈ Finset.range 23, expTerm (y p*x) (k+1))+2*expTerm x 24 := by
    intro p hp
    have hnon := mul_nonneg (hy p hp).1 hx
    have hle : y p*x ≤ x := by nlinarith [(hy p hp).2]
    have he := exp_tail_le_two hnon 24 (by norm_num; linarith)
    have ht := expTerm_mono hnon hle 24
    rw [expPartial_succ] at he
    linarith
  calc
    weightedExp P a y x ≤ ∑ p ∈ P,
        a p*((∑ k ∈ Finset.range 23, expTerm (y p*x) (k+1))+2*expTerm x 24) :=
      Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) (ha p hp))
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [weighted_taylor_identity]
      congr 1
      rw [← Finset.sum_mul]
      ring

theorem taylor_difference_identity (P : Finset ℕ) (a y : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (∑ p ∈ P, a p*(y p)^(k+1))*expTerm x (k+1)) -
      2*einPartial x n =
    ∑ k ∈ Finset.range n, correctionCoefficient P a y (k+1)*expTerm x (k+1) := by
  unfold einPartial
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  unfold einTerm correctionCoefficient
  ring

/-- Keeping only positive coefficients gives a bound uniform for 0<=x<=X. -/
theorem correction_polynomial_bound (P : Finset ℕ) (a y : ℕ → ℝ)
    {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) :
    (∑ k ∈ Finset.range 23, correctionCoefficient P a y (k+1)*expTerm x (k+1)) ≤
      correctionPolynomial P a y X := by
  apply Finset.sum_le_sum
  intro k hk
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (expTerm_nonneg hx _)).trans
    (mul_le_mul_of_nonneg_left (expTerm_mono hx hxX _) (le_max_right _ _))

/-- The exact real tail24 constant used by precompute_rr_above.
The mass bound is later certified for all primes 5<=p<2000. -/
theorem correction_tail24 {P : Finset ℕ} {a y : ℕ → ℝ}
    (ha : ∀ p ∈ P, 0 ≤ a p) (hy : ∀ p ∈ P, 0 ≤ y p ∧ y p ≤ 1)
    (hmass : (∑ p ∈ P, a p) ≤ 12) {x X : ℝ}
    (hx : 0 ≤ x) (hxX : x ≤ X) (hX4 : X ≤ 4) :
    weightedExp P a y x-2*ein x ≤
      correctionPolynomial P a y X+24*expTerm X 24 := by
  have he := weighted_exp_upper ha hy hx (hxX.trans hX4)
  have hei := einPartial_le hx 23
  have hid := taylor_difference_identity P a y x 23
  have hpoly := correction_polynomial_bound P a y hx hxX
  have htail := mul_le_mul_of_nonneg_right hmass (expTerm_nonneg hx 24)
  have hmono := expTerm_mono hx hxX 24
  nlinarith

end RankinSeries
end Goldbach
