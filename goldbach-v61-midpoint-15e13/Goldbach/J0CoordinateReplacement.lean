import Goldbach.J0StepWindow
import Goldbach.CartesianWindowLayers

/-! A genuine J0 coordinate can be replaced by its density integral, with
all other coordinates still discrete. Full nonsmooth iteration is separate. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace WindowTensor

theorem discrete_add (B : Finset ℕ) (v : ℕ → ℝ) (n m : ℕ)
    (F : List ℝ → ℝ) (xs : List ℝ) :
    discrete B v (n+m) F xs = discrete B v n (fun ys => discrete B v m F ys) xs := by
  induction n generalizing xs with
  | zero => simp [discrete]
  | succ n ih => simp only [Nat.succ_add, discrete, ih]

theorem window_product_lower {z U : ℝ} (hz : 0 ≤ z) {xs : List ℝ}
    (hx : inWindow z U xs) : z^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := (hx t (by simp)).1
    have htail : inWindow z U xs := fun x h => hx x (by simp [h])
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have h := mul_le_mul ht (ih htail) (pow_nonneg hz _) (hz.trans ht)
    simpa only [mul_comm] using h

/-- Finite positive outer coordinates amplify a uniform error by mass^n. -/
theorem discrete_difference_bound (B : Finset ℕ) (v : ℕ → ℝ) (z U : ℝ)
    (N : ℕ) (F G : List ℝ → ℝ) {E : ℝ}
    (hv : ∀ p ∈ B, 0 ≤ v p) (hB : ∀ p ∈ B, (p : ℝ) ∈ Icc z U)
    (hFG : ∀ xs : List ℝ, xs.length=N → inWindow z U xs → |F xs-G xs| ≤ E) :
    |discrete B v N F []-discrete B v N G []| ≤ E*(∑ p ∈ B, v p)^N := by
  have aux : ∀ n, ∀ xs : List ℝ, xs.length+n=N → inWindow z U xs →
      |discrete B v n F xs-discrete B v n G xs| ≤ E*(∑ p ∈ B, v p)^n := by
    intro n
    induction n with
    | zero => intro xs hlen hx; simpa only [discrete,pow_zero,mul_one] using hFG xs (by omega) hx
    | succ n ih =>
      intro xs hlen hx
      have h := weighted_difference_bound B v
        (fun p => discrete B v n F ((p : ℝ)::xs))
        (fun p => discrete B v n G ((p : ℝ)::xs)) hv
        (fun p hp => ih _ (by simp only [List.length_cons]; omega) (inWindow_cons (hB p hp) hx))
      calc
        _ ≤ (∑ p ∈ B, v p)*(E*(∑ p ∈ B, v p)^n) := h
        _ = E*(∑ p ∈ B, v p)^(n+1) := by rw [pow_succ]; ring
  exact aux N [] (by simp) (inWindow_nil z U)

end WindowTensor
namespace ArithmeticSupports
open Cartesian WindowTensor

def j0LastCoordinateHybrid (z U W : ℝ) (n : ℕ) : ℝ :=
  discrete (primeJWindow z U) LogDP.jWeight n
    (fun xs => model z U jDensity 1 (cofactorKernel W J0Inclusive) xs) []

theorem J0_prefix_error {W z U C D : ℝ} (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hD : 0 < D)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |weightedJWindow z U (fun t => J0Inclusive (W/(t*D)))-
      (∫ t in z..U, J0Inclusive (W/(t*D))*jDensity t)| ≤
      jWeightLogError z*J0Inclusive (W/(D*z)) := by
  have he : (fun t => J0Inclusive (W/(t*D))) = (fun t => J0Inclusive ((W/D)/t)) := by
    funext t
    rw [div_div, mul_comm D t]
  rw [he]
  simpa only [div_div,mul_comm] using
    J0_cofactor_error_of_reciprocal_envelope (div_nonneg hW hD.le) hz hzu hRS

/-- This replaces exactly one innermost coordinate of the real J0 kernel.
The other n coordinates remain prime sums; no smooth-section hypothesis occurs. -/
theorem J0_one_coordinate_error (n : ℕ) {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U (n+1) (cofactorKernel W J0Inclusive)-j0LastCoordinateHybrid z U W n| ≤
      (jWeightLogError z*J0Inclusive (W/z^(n+1))) *
        (firstMass (primeJWindow z U) LogDP.jWeight)^n := by
  rw [jDiscreteBox, discrete_add, j0LastCoordinateHybrid]
  apply discrete_difference_bound _ _ z U n _ _ (primeJWindow_weight_nonneg hz hzu)
    (fun p hp => ((mem_primeJWindow (by linarith : 0 ≤ U)).mp hp).2)
  intro xs hlen hx
  have hz0 : 0 < z := by linarith
  have hprod : z^n ≤ xs.prod := by simpa only [hlen] using window_product_lower hz0.le hx
  have hD : 0 < xs.prod := (pow_pos hz0 n).trans_le hprod
  have h := J0_prefix_error hW hz hzu hD hRS
  change |discrete (primeJWindow z U) LogDP.jWeight 1 (cofactorKernel W J0Inclusive) xs-
    model z U jDensity 1 (cofactorKernel W J0Inclusive) xs| ≤
      jWeightLogError z*J0Inclusive (W/(xs.prod*z)) at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (jWeightLogError_nonneg hz)
  apply J0Inclusive_monotone
  apply div_le_div_of_nonneg_left hW (pow_pos hz0 _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right hprod hz0.le

theorem J0_one_coordinate_log_error (n : ℕ) {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U (n+1) (cofactorKernel W J0Inclusive)-j0LastCoordinateHybrid z U W n| ≤
      jWeightLogError z*J0Inclusive (W/z^(n+1))*(jWeightLogEnvelope z U)^n := by
  apply (J0_one_coordinate_error n hW hz hzu hRS).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (jWeightLogError_nonneg hz) (J0Inclusive_nonneg _))
  exact pow_le_pow_left₀ (firstMass_nonneg (primeJWindow_weight_nonneg hz hzu))
    (primeJWindow_mass_le_envelope hz hzu hRS) n

theorem J0_quad_first_replacement {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |j0QuadCartesian (primeJWindow z U) W-j0LastCoordinateHybrid z U W 3/24| ≤
      jWeightLogError z*J0Inclusive (W/z^4)*(jWeightLogEnvelope z U)^3/24 := by
  rw [← jBox_J0_quad]
  have h := div_le_div_of_nonneg_right (J0_one_coordinate_log_error 3 hW hz hzu hRS)
    (by norm_num : (0 : ℝ) ≤ 24)
  simpa only [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)] using h

end ArithmeticSupports
end Goldbach
