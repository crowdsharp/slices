import BrunTitchmarsh.SmallWheelUpsilonErrors
import BrunTitchmarsh.JEnvelopeTransfer

/-! Sharper J-count errors by retaining the smaller convolution weights. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction
set_option Elab.async false

/-- Each distinct prime contributes a factor two to the Upsilon weight. -/
theorem convolutionWeight_eq_pow_two_mul_jWeight (M n : ℕ) :
    convolutionWeight M n = (2 : ℝ)^n.primeFactors.card * jWeight M n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [jWeight, convolutionWeight, coprimeRestriction_apply, coprimeRestriction_apply]
  split_ifs
  · rw [pmul_apply, pmul_apply, prodPrimeFactors_apply hn, prodPrimeFactors_apply hn]
    have h : (∏ p ∈ n.primeFactors, (-2 : ℝ)/((p : ℝ)-1)) =
        (2 : ℝ)^n.primeFactors.card * ∏ p ∈ n.primeFactors, (-1 : ℝ)/((p : ℝ)-1) := by
      calc
        _ = ∏ p ∈ n.primeFactors, (2 : ℝ)*((-1 : ℝ)/((p : ℝ)-1)) := by
          apply prod_congr rfl
          intro p _
          ring
        _ = _ := by rw [prod_mul_distrib]; simp
    rw [h]
    ring
  · simp

/-- Away from the unit term, the J weight is at most half the Upsilon weight. -/
theorem two_mul_jWeight_abs_le {M n : ℕ} (hn : n ≠ 1) :
    2*|jWeight M n| ≤ |convolutionWeight M n| := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hc : 1 ≤ n.primeFactors.card := by
    apply card_pos.mpr
    exact Nat.nonempty_primeFactors.mpr (by omega)
  have hp : (2 : ℝ) ≤ (2 : ℝ)^n.primeFactors.card := by
    calc
      (2 : ℝ) = (2 : ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc
  rw [convolutionWeight_eq_pow_two_mul_jWeight, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^n.primeFactors.card)]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-- The exceptional unit term is retained exactly in the total absolute mass. -/
theorem jWeight_halfMass_refined (M : ℕ) :
    (∑' d : ℕ, |jWeight M d|/Real.sqrt d) ≤ (convolutionHalfMass M+1)/2 := by
  have hi : Summable (fun d : ℕ => if d = 1 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {1})
    intro d hd
    simp only [mem_singleton] at hd
    simp [hd]
  have h := Summable.tsum_le_tsum
    (f := fun d : ℕ => 2*(|jWeight M d|/Real.sqrt d))
    (g := fun d : ℕ => |convolutionWeight M d|/Real.sqrt d + if d = 1 then 1 else 0)
    (fun d => by
      by_cases hd : d = 1
      · norm_num [hd, jWeight_one, convolutionWeight_one]
      · simp only [if_neg hd, add_zero]
        have h := div_le_div_of_nonneg_right (two_mul_jWeight_abs_le (M := M) hd)
          (Real.sqrt_nonneg d)
        simpa only [mul_div_assoc] using h)
    ((jWeight_abs_summable M).mul_left 2)
    ((convolutionWeight_abs_summable M).add hi)
  rw [tsum_mul_left, (convolutionWeight_abs_summable M).tsum_add hi] at h
  simp only [tsum_ite_eq, convolutionHalfMass] at h ⊢
  linarith

/-- An all-real weighted-count envelope retaining the refined absolute mass. -/
theorem jCount_error_density_refined {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X-squarefreeDensity M*X| ≤ κ*Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X-density M*X| ≤
      max κ (squarefreeDensity M)*Real.sqrt X*((convolutionHalfMass M+1)/2) := by
  have h := jCount_error_bound (squarefreeDensity_nonneg M) hQ (jWeight_abs_summable M) hX
  have hm : squarefreeDensity M*X*(∑' d : ℕ, jWeight M d/d) = density M*X := by
    rw [← squarefreeDensity_mul_jMean hM]
    ring
  rw [hm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (jWeight_halfMass_refined M)
    (mul_nonneg ((squarefreeDensity_nonneg M).trans (le_max_right _ _)) (Real.sqrt_nonneg X)))

end BrunTitchmarsh
