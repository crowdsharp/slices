import TwinBrunSieve.HarmonicRealError
import TwinBrunSieve.StieltjesConstant
import TwinBrunSieve.ConvolutionRemainder

/-! Exact error expansion and a uniform bound for the harmonic contribution.
These are inputs to the remaining large-cutoff divisor estimate. -/
namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 2000000

noncomputable def weightedHarmonicError (x : ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, harmonicLogError (x/(n : ℝ))/(n : ℝ)

theorem sum_Icc_natCast (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ)) = (M : ℝ)*((M : ℝ)+1)/2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

/-- Rational pointwise majorant after division by the hyperbola index. -/
theorem harmonic_error_quotient_bound {x : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hx : (n : ℝ) ≤ x) :
    |harmonicLogError (x/(n : ℝ))/(n : ℝ)| ≤ 1/(2*x)+(n : ℝ)/(12*x^2) := by
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hx0 := hn0.trans_le hx
  have hy : 1 ≤ x/(n : ℝ) := (one_le_div hn0).mpr hx
  have h := div_le_div_of_nonneg_right (harmonicLogError_abs hy) hn0.le
  rw [abs_div,abs_of_pos hn0]
  convert h using 1
  field_simp
  <;> ring

/-- The weighted harmonic contribution has an explicit uniform majorant. -/
theorem weightedHarmonicError_abs {x : ℝ} {M : ℕ} (hx0 : 0 < x)
    (hM : (M : ℝ) ≤ x) :
    |weightedHarmonicError x M| ≤ (M : ℝ)/(2*x)+(M : ℝ)*((M : ℝ)+1)/(24*x^2) := by
  have hterms : (∑ n ∈ Finset.Icc 1 M,
      |harmonicLogError (x/(n : ℝ))/(n : ℝ)|) ≤
      ∑ n ∈ Finset.Icc 1 M, (1/(2*x)+(n : ℝ)/(12*x^2)) := by
    apply Finset.sum_le_sum
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact harmonic_error_quotient_bound h.1 ((by exact_mod_cast h.2 : (n : ℝ) ≤ M).trans hM)
  have hs : (∑ n ∈ Finset.Icc 1 M, (1/(2*x)+(n : ℝ)/(12*x^2))) =
      (M : ℝ)/(2*x)+(M : ℝ)*((M : ℝ)+1)/(24*x^2) := by
    rw [Finset.sum_add_distrib]
    simp only [← Finset.sum_div]
    rw [sum_Icc_natCast]
    simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id,nsmul_eq_mul]
    push_cast
    ring
  unfold weightedHarmonicError
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hterms.trans_eq hs)

/-- Re-express the exact hyperbola sum in terms of harmonic errors. -/
theorem weightedDivisorSum_harmonic_error {x : ℝ} {M : ℕ} (hx : 0 < x)
    (hlo : M*M ≤ ⌊x⌋₊) (hhi : ⌊x⌋₊ < (M+1)*(M+1)) :
    (weightedDivisorSum x : ℝ) =
      2*(Real.log x+Real.eulerMascheroniConstant)*(harmonic M : ℝ)-
        (harmonic M : ℝ)^2-2*logHarmonicSum M+2*weightedHarmonicError x M := by
  have hD := divisorWeightedPartial_hyperbola hlo hhi
  have hDR := congrArg (fun q : ℚ => (q : ℝ)) hD
  push_cast at hDR
  have hH : (harmonic M : ℝ) = ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_eq_sum_Icc M)
    push_cast at h
    exact h
  have hs : (∑ n ∈ Finset.Icc 1 M,
      (n : ℝ)⁻¹*(harmonic (⌊x⌋₊/n) : ℝ)) =
      (Real.log x+Real.eulerMascheroniConstant)*(harmonic M : ℝ)-
        logHarmonicSum M+weightedHarmonicError x M := by
    rw [hH]
    unfold logHarmonicSum weightedHarmonicError
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have h := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    unfold harmonicLogError
    simp only [Nat.floor_div_natCast]
    rw [Real.log_div hx.ne' hn0]
    simp only [div_eq_mul_inv]
    ring
  rw [hs] at hDR
  change (weightedDivisorSum x : ℝ) = _ at hDR
  linarith

/-- The remaining divisor error is exactly a small finite analytic expression.
The first Stieltjes constant here has its proved standard limiting meaning. -/
theorem divisor_error_hyperbola_expansion {x : ℝ} {M : ℕ} (hx : 0 < x)
    (hlo : M*M ≤ ⌊x⌋₊) (hhi : ⌊x⌋₊ < (M+1)*(M+1)) :
    divisorLogError (2*Real.eulerMascheroniConstant)
      (Real.eulerMascheroniConstant^2-2*firstStieltjesConstant) x =
    -(Real.log x-2*Real.log M)^2/2+
      2*(Real.log x-Real.log M)*((harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant)-
      ((harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant)^2-
      Real.log M/(M : ℝ)-(1-Real.log M)/(6*(M : ℝ)^2)-
      2*(stieltjesCenter M-firstStieltjesConstant)+2*weightedHarmonicError x M := by
  rw [divisorLogError,weightedDivisorSum_harmonic_error hx hlo hhi]
  unfold divisorLogPolynomial stieltjesCenter
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end TwinBrunSieve
