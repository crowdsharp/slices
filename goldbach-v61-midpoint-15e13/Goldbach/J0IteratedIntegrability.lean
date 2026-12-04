import Goldbach.J0CoordinateReplacement

/-! Parameterized cofactor sums and nested integrals. Monotonicity proves
integrability of every J0 section, including all discontinuities. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian WindowTensor

def cofactorSum (z U : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, W => f W
  | n+1, f, W => ∑ p ∈ primeJWindow z U, LogDP.jWeight p*cofactorSum z U n f (W/p)

def cofactorIntegral (z U : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, W => f W
  | n+1, f, W => ∫ t in z..U, cofactorIntegral z U n f (W/t)*jDensity t

theorem discrete_cofactor_prefix (z U : ℝ) (n : ℕ) (f : ℝ → ℝ) (W : ℝ) (xs : List ℝ) :
    discrete (primeJWindow z U) LogDP.jWeight n (cofactorKernel W f) xs =
      cofactorSum z U n f (W/xs.prod) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [discrete,cofactorSum,ih,List.prod_cons,div_div]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm (p : ℝ) xs.prod]

theorem model_cofactor_prefix (z U : ℝ) (n : ℕ) (f : ℝ → ℝ) (W : ℝ) (xs : List ℝ) :
    model z U jDensity n (cofactorKernel W f) xs = cofactorIntegral z U n f (W/xs.prod) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [model,cofactorIntegral,ih,List.prod_cons,div_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [mul_comm t xs.prod]

theorem jDiscreteBox_cofactor (z U W : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    jDiscreteBox z U n (cofactorKernel W f) = cofactorSum z U n f W := by
  simp only [jDiscreteBox,discrete_cofactor_prefix,List.prod_nil,div_one]

theorem jModelBox_cofactor (z U W : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    jModelBox z U n (cofactorKernel W f) = cofactorIntegral z U n f W := by
  simp only [jModelBox,model_cofactor_prefix,List.prod_nil,div_one]

/-- A monotone nonnegative-parameter function has integrable cofactor sections.
This uses monotonicity, not differentiation or continuity of the kernel. -/
theorem monotone_cofactor_integrable {z U W : ℝ} {f : ℝ → ℝ}
    (hz : 1 < z) (hzu : z ≤ U) (hW : 0 ≤ W) (hf : MonotoneOn f (Ici 0)) :
    IntervalIntegrable (fun t => f (W/t)*jDensity t) volume z U := by
  have ha : AntitoneOn (fun t => f (W/t)) (Icc z U) := by
    intro a ha b hb hab
    have hapos : 0 < a := by linarith [ha.1]
    have hbpos : 0 < b := by linarith [hb.1]
    exact hf (div_nonneg hW hbpos.le) (div_nonneg hW hapos.le)
      (div_le_div_of_nonneg_left hW hapos hab)
  have hai : IntervalIntegrable (fun t => f (W/t)) volume z U :=
    (ha.mono (by rw [uIcc_of_le hzu])).intervalIntegrable
  exact hai.mul_continuousOn ((continuousOn_jWindowDensity hz).mono (by rw [uIcc_of_le hzu]))

theorem cofactorSum_J0_nonneg {z U : ℝ} (hz : 3 < z) (hzu : z ≤ U) (n : ℕ) (W : ℝ) :
    0 ≤ cofactorSum z U n J0Inclusive W := by
  induction n generalizing W with
  | zero => exact J0Inclusive_nonneg W
  | succ n ih => exact Finset.sum_nonneg (fun p hp =>
      mul_nonneg (primeJWindow_weight_nonneg hz hzu p hp) (ih (W/p)))

theorem cofactorSum_J0_monotone {z U : ℝ} (hz : 3 < z) (hzu : z ≤ U) (n : ℕ) :
    Monotone (cofactorSum z U n J0Inclusive) := by
  induction n with
  | zero => exact J0Inclusive_monotone
  | succ n ih =>
    intro A B hAB
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right hAB (Nat.cast_nonneg p)))
      (primeJWindow_weight_nonneg hz hzu p hp)

theorem cofactorSum_J0_integrable {z U W : ℝ} (hz : 3 < z) (hzu : z ≤ U)
    (hW : 0 ≤ W) (n : ℕ) :
    IntervalIntegrable (fun t => cofactorSum z U n J0Inclusive (W/t)*jDensity t) volume z U :=
  monotone_cofactor_integrable (by linarith) hzu hW ((cofactorSum_J0_monotone hz hzu n).monotoneOn _)

theorem cofactorIntegral_J0_nonneg {z U : ℝ} (hz : 1 < z) (hzu : z ≤ U) (n : ℕ) (W : ℝ) :
    0 ≤ cofactorIntegral z U n J0Inclusive W := by
  induction n generalizing W with
  | zero => exact J0Inclusive_nonneg W
  | succ n ih =>
    exact intervalIntegral.integral_nonneg hzu
      (fun t ht => mul_nonneg (ih (W/t)) (jDensity_nonneg hz ht))

theorem cofactorIntegral_J0_monotone {z U : ℝ} (hz : 1 < z) (hzu : z ≤ U) (n : ℕ) :
    MonotoneOn (cofactorIntegral z U n J0Inclusive) (Ici 0) := by
  induction n with
  | zero => exact J0Inclusive_monotone.monotoneOn _
  | succ n ih =>
    intro A hA B hB hAB
    apply intervalIntegral.integral_mono_on hzu
      (monotone_cofactor_integrable hz hzu hA ih) (monotone_cofactor_integrable hz hzu hB ih)
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    exact mul_le_mul_of_nonneg_right (ih (div_nonneg hA ht0) (div_nonneg hB ht0)
      (div_le_div_of_nonneg_right hAB ht0)) (jDensity_nonneg hz ht)

theorem cofactorIntegral_J0_integrable {z U W : ℝ} (hz : 1 < z) (hzu : z ≤ U)
    (hW : 0 ≤ W) (n : ℕ) :
    IntervalIntegrable (fun t => cofactorIntegral z U n J0Inclusive (W/t)*jDensity t) volume z U :=
  monotone_cofactor_integrable hz hzu hW (cofactorIntegral_J0_monotone hz hzu n)

/-- Only a finite sum is exchanged with an integral. No integral-order swap
is needed, and all terms are integrable by the preceding monotonicity proof. -/
theorem cofactorSum_integral_commute {z U W : ℝ} (hz : 3 < z) (hzu : z ≤ U)
    (hW : 0 ≤ W) (n : ℕ) :
    cofactorSum z U n (fun V => ∫ t in z..U, J0Inclusive (V/t)*jDensity t) W =
      ∫ t in z..U, cofactorSum z U n J0Inclusive (W/t)*jDensity t := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ p ∈ primeJWindow z U, (0 : ℝ) ≤ p := fun p _ => Nat.cast_nonneg p
    simp only [cofactorSum]
    simp_rw [Finset.sum_mul]
    have hi : ∀ p ∈ primeJWindow z U, IntervalIntegrable
        (fun t => LogDP.jWeight p*cofactorSum z U n J0Inclusive ((W/t)/p)*jDensity t) volume z U := by
      intro p hmem
      have h := (cofactorSum_J0_integrable hz hzu (div_nonneg hW (hp p hmem)) n).const_mul (LogDP.jWeight p)
      simpa only [div_div,mul_comm,mul_left_comm,mul_assoc] using h
    rw [intervalIntegral.integral_finset_sum hi]
    apply Finset.sum_congr rfl
    intro p hmem
    rw [ih (div_nonneg hW (hp p hmem))]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [div_div,div_div,mul_comm (p : ℝ) t]
    ring

theorem j0Hybrid_eq_integral_sum {z U W : ℝ} (hz : 3 < z) (hzu : z ≤ U)
    (hW : 0 ≤ W) (n : ℕ) :
    j0LastCoordinateHybrid z U W n =
      ∫ t in z..U, cofactorSum z U n J0Inclusive (W/t)*jDensity t := by
  unfold j0LastCoordinateHybrid
  simp_rw [model_cofactor_prefix]
  change discrete (primeJWindow z U) LogDP.jWeight n
    (cofactorKernel W (fun V => ∫ t in z..U, J0Inclusive (V/t)*jDensity t)) [] = _
  rw [discrete_cofactor_prefix,List.prod_nil,div_one]
  exact cofactorSum_integral_commute hz hzu hW n

end ArithmeticSupports
end Goldbach
