import Subcubic.WindowFirstErrorCertificates

namespace Subcubic
open Oppermann
open scoped BigOperators

theorem window_first_prime_error_factor {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) :
    windowFirstPrimeError w X =
      (10/w.b₀^3*windowFirstEndpointUpper w)/(Real.log X)^3 := by
  dsimp [windowFirstPrimeError]
  rw [mul_pow]
  field_simp [(window_boundaries_positive hw).1.ne',
    (Real.log_pos (window_base_gt_one hw hX)).ne']

theorem tableWindow_first_error_bound (i : Fin 10) {X : ℝ}
    (hX : (tableWindow i).N ≤ X) :
    windowFirstPrimeError (tableWindow i) X ≤ tableFirstErrorCoefficient i/(Real.log X)^3 := by
  rw [window_first_prime_error_factor (tableWindow_admissible i) hX]
  exact (div_le_div_iff_of_pos_right
    (pow_pos (Real.log_pos (window_base_gt_one (tableWindow_admissible i) hX)) 3)).mpr
      (tableFirstErrorCoefficient_valid i)

theorem tableWindow_first_error_base_bound (i : Fin 10) {X : ℝ}
    (hX : (tableWindow i).N ≤ X) :
    windowFirstPrimeError (tableWindow i) X ≤
      tableFirstErrorCoefficient i/(Real.log (tableWindow i).N)^3 := by
  have hN := window_base_gt_one (tableWindow_admissible i) (X := (tableWindow i).N) le_rfl
  exact (tableWindow_first_error_bound i hX).trans
    (div_le_div_of_nonneg_left (tableFirstErrorCoefficient_positive i).le
      (pow_pos (Real.log_pos hN) 3)
      (pow_le_pow_left₀ (Real.log_pos hN).le (Real.log_le_log (by linarith) hX) 3))

theorem tableWindow_first_prime_main_certified (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₀) (X^(tableWindow i).b₃),
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) <
      (Real.exp γ/(tableWindow i).k₁)*
        (tableFirstIntegralUpper i+tableFirstErrorCoefficient i/(Real.log X)^3) :=
  (tableWindow_first_prime_main i hgreaves hprime hform hX).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_left (tableWindow_first_error_bound i hX) _)
      (div_pos (Real.exp_pos γ) (tableWindow_admissible i).k₁_pos).le)

theorem tableWindow_first_prime_main_uniform (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₀) (X^(tableWindow i).b₃),
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) <
      (Real.exp γ/(tableWindow i).k₁)*
        (tableFirstIntegralUpper i+tableFirstErrorCoefficient i/(Real.log (tableWindow i).N)^3) :=
  (tableWindow_first_prime_main i hgreaves hprime hform hX).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_left (tableWindow_first_error_base_bound i hX) _)
      (div_pos (Real.exp_pos γ) (tableWindow_admissible i).k₁_pos).le)

end Subcubic
