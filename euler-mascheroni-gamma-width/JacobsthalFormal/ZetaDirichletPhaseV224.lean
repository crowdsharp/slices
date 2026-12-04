import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Absolutely convergent von Mangoldt series with their complex phases retained.
These identities support quantitative logarithmic-derivative estimates. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def zetaMangoldtCoefficient (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

def zetaNegativeLogDerivative (s : ℂ) : ℂ := -deriv riemannZeta s / riemannZeta s

def zetaMangoldtWeight (σ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ)^σ

/-- The actual analytic logarithmic derivative equals its absolutely convergent series. -/
theorem zetaNegativeLogDerivative_eq_series {s : ℂ} (hs : 1 < s.re) :
    zetaNegativeLogDerivative s = ∑' n, LSeries.term zetaMangoldtCoefficient s n := by
  exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

theorem zetaMangoldt_series_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term zetaMangoldtCoefficient s) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt hs

theorem zetaMangoldtWeight_nonneg (σ : ℝ) (n : ℕ) :
    0 ≤ zetaMangoldtWeight σ n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The norm is independent of the height of the complex argument. -/
theorem zetaMangoldt_term_norm (s : ℂ) (n : ℕ) :
    ‖LSeries.term zetaMangoldtCoefficient s n‖ = zetaMangoldtWeight s.re n := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight]
  · simp [hn, zetaMangoldtCoefficient, zetaMangoldtWeight,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- The real part keeps the oscillatory cosine rather than replacing it by its norm. -/
theorem zetaMangoldt_term_re (s : ℂ) (n : ℕ) :
    (LSeries.term zetaMangoldtCoefficient s n).re =
      zetaMangoldtWeight s.re n * Real.cos (s.im * Real.log n) := by
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hnC]
  simp only [zetaMangoldtCoefficient, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le, Complex.neg_re,
    Complex.neg_im, Complex.mul_im, mul_zero, zero_add, mul_neg]
  rw [Real.cos_neg, zetaMangoldtWeight, Real.rpow_def_of_pos hnR, div_eq_mul_inv,
    ← Real.exp_neg]
  rw [mul_comm s.im (Real.log n)]
  ring_nf

theorem zetaMangoldtWeight_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (zetaMangoldtWeight σ) := by
  have h := (zetaMangoldt_series_summable (s := (σ : ℂ)) hσ).norm
  simpa only [zetaMangoldt_term_norm, Complex.ofReal_re] using h

end
end JacobsthalFormal
