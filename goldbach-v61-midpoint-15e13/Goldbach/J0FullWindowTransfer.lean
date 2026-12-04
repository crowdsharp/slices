import Goldbach.J0IteratedIntegrability

/-! Full fixed-order replacement for the actual discontinuous J0 kernel.
Only the uniform reciprocal-prime envelope remains an analytic premise. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace WindowTensor

theorem errorBudget_mono_cap (n : ℕ) {ε M K w : ℝ} (he : 0 ≤ ε) (hw : 0 ≤ w) (hMK : M ≤ K) :
    errorBudget n ε M w ≤ errorBudget n ε K w := by
  unfold errorBudget
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMK (mul_nonneg (Nat.cast_nonneg n) he)) (pow_nonneg hw _)

/-- A pointwise error is amplified by the integral of a nonnegative density. -/
theorem density_integral_error {a b E : ℝ} {f g ρ : ℝ → ℝ} (hab : a ≤ b)
    (hiρ : IntervalIntegrable ρ volume a b) (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hf : IntervalIntegrable (fun t => f t*ρ t) volume a b)
    (hg : IntervalIntegrable (fun t => g t*ρ t) volume a b)
    (he : ∀ t ∈ Icc a b, |f t-g t| ≤ E) :
    |(∫ t in a..b, f t*ρ t)-(∫ t in a..b, g t*ρ t)| ≤ E*(∫ t in a..b, ρ t) := by
  have hlo := intervalIntegral.integral_mono_on hab (hiρ.const_mul (-E)) (hf.sub hg)
    (fun t ht => by have h := (abs_le.mp (he t ht)).1; have hp := hρ t ht; nlinarith)
  have hhi := intervalIntegral.integral_mono_on hab (hf.sub hg) (hiρ.const_mul E)
    (fun t ht => by have h := (abs_le.mp (he t ht)).2; have hp := hρ t ht; nlinarith)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hf hg] at hlo hhi
  exact abs_le.mpr ⟨by linarith,hhi⟩

end WindowTensor
namespace ArithmeticSupports
open Cartesian WindowTensor

theorem J0_section_cap {W z U t : ℝ} (hW : 0 ≤ W) (hz : 0 < z)
    (ht : t ∈ Icc z U) (n : ℕ) :
    J0Inclusive ((W/t)/z^n) ≤ J0Inclusive (W/z^(n+1)) := by
  rw [div_div]
  apply J0Inclusive_monotone
  apply div_le_div_of_nonneg_left hW (pow_pos hz _)
  have h := mul_le_mul_of_nonneg_right ht.1 (pow_nonneg hz.le n)
  simpa only [pow_succ,mul_comm] using h

/-- Every coordinate is replaced. All integrability and finite sum/integral
exchanges are proved; no smoothness hypothesis is imposed on J0. -/
theorem J0_full_iterated_error (N : ℕ) {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |cofactorSum z U N J0Inclusive W-cofactorIntegral z U N J0Inclusive W| ≤
      errorBudget N (jWeightLogError z) (J0Inclusive (W/z^N)) (jWeightLogEnvelope z U) := by
  have hz1 : 1 < z := by linarith
  have hz0 : 0 < z := by linarith
  have he := jWeightLogError_nonneg hz
  have hw := jWeightLogEnvelope_nonneg hz hzu
  induction N generalizing W with
  | zero => simp only [cofactorSum,cofactorIntegral,sub_self,abs_zero,errorBudget_zero,le_refl]
  | succ n ih =>
    let M := J0Inclusive (W/z^(n+1))
    let E := errorBudget n (jWeightLogError z) M (jWeightLogEnvelope z U)
    have hpoint : ∀ t ∈ Icc z U,
        |cofactorSum z U n J0Inclusive (W/t)-cofactorIntegral z U n J0Inclusive (W/t)| ≤ E := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      exact (ih (div_nonneg hW ht0)).trans (errorBudget_mono_cap n he hw (J0_section_cap hW hz0 ht n))
    have hint := density_integral_error hzu (jDensity_integrable hz1 hzu)
      (fun t ht => jDensity_nonneg hz1 ht)
      (cofactorSum_J0_integrable hz hzu hW n) (cofactorIntegral_J0_integrable hz1 hzu hW n) hpoint
    have hint' := hint.trans (mul_le_mul_of_nonneg_left (jDensity_mass_le hz hzu)
      (errorBudget_nonneg n he (J0Inclusive_nonneg _) hw))
    have houter := J0_one_coordinate_log_error n hW hz hzu hRS
    rw [jDiscreteBox_cofactor,j0Hybrid_eq_integral_sum hz hzu hW n] at houter
    calc
      _ ≤ |cofactorSum z U (n+1) J0Inclusive W-
          (∫ t in z..U, cofactorSum z U n J0Inclusive (W/t)*jDensity t)| +
          |(∫ t in z..U, cofactorSum z U n J0Inclusive (W/t)*jDensity t)-
            cofactorIntegral z U (n+1) J0Inclusive W| := abs_sub_le _ _ _
      _ ≤ jWeightLogError z*M*(jWeightLogEnvelope z U)^n + E*jWeightLogEnvelope z U :=
        add_le_add houter hint'
      _ = errorBudget (n+1) (jWeightLogError z) M (jWeightLogEnvelope z U) := by
        rw [errorBudget_succ]
        dsimp only [E]
        ring

theorem J0_full_box_error (N : ℕ) {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U N (cofactorKernel W J0Inclusive)-jModelBox z U N (cofactorKernel W J0Inclusive)| ≤
      (N : ℝ)*jWeightLogError z*J0Inclusive (W/z^N)*(jWeightLogEnvelope z U)^(N-1) := by
  rw [jDiscreteBox_cofactor,jModelBox_cofactor]
  exact J0_full_iterated_error N hW hz hzu hRS

theorem J0_normalized_integral_error (n : ℕ) {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |cofactorSum z U (n+1) J0Inclusive W/((n+1).factorial : ℝ)-
      cofactorIntegral z U (n+1) J0Inclusive W/((n+1).factorial : ℝ)| ≤
      jWeightLogError z*J0Inclusive (W/z^(n+1))*(jWeightLogEnvelope z U)^n/(n.factorial : ℝ) := by
  have h := div_le_div_of_nonneg_right (J0_full_iterated_error (n+1) hW hz hzu hRS)
    (show 0 ≤ ((n+1).factorial : ℝ) by positivity)
  rw [errorBudget_div_factorial] at h
  simpa only [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ ((n+1).factorial : ℝ) by positivity)] using h

theorem J0_pair_integral_error {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |j0PairCartesian (primeJWindow z U) W-cofactorIntegral z U 2 J0Inclusive W/2| ≤
      jWeightLogError z*J0Inclusive (W/z^2)*jWeightLogEnvelope z U := by
  rw [← jBox_J0_pair,jDiscreteBox_cofactor]
  simpa only [Nat.factorial,Nat.cast_ofNat,Nat.cast_one,Nat.mul_one,pow_one,div_one]
    using J0_normalized_integral_error 1 hW hz hzu hRS

theorem J0_triple_integral_error {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |j0TripleCartesian (primeJWindow z U) W-cofactorIntegral z U 3 J0Inclusive W/6| ≤
      jWeightLogError z*J0Inclusive (W/z^3)*(jWeightLogEnvelope z U)^2/2 := by
  rw [← jBox_J0_triple,jDiscreteBox_cofactor]
  convert J0_normalized_integral_error 2 hW hz hzu hRS using 1

theorem J0_quad_integral_error {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |j0QuadCartesian (primeJWindow z U) W-cofactorIntegral z U 4 J0Inclusive W/24| ≤
      jWeightLogError z*J0Inclusive (W/z^4)*(jWeightLogEnvelope z U)^3/6 := by
  rw [← jBox_J0_quad,jDiscreteBox_cofactor]
  convert J0_normalized_integral_error 3 hW hz hzu hRS using 1

end ArithmeticSupports
end Goldbach
