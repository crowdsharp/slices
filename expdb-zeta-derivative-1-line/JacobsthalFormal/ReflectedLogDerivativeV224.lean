import JacobsthalFormal.FiniteLogDerivativeV224

/-! Explicit reflected-factor contributions for the radii 5/4 and 3/2. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The denominator of the correction contributed by a reflected zero. -/
def reflectedZeroDenominator (c a z : ℂ) : ℂ :=
  (3/2:ℂ)^2-conj (a-c)*(z-c)

/-- A reflected zero cannot enter the outer closed disk. -/
theorem reflectedZeroDenominator_lower {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    (3/8:ℝ) ≤ ‖reflectedZeroDenominator c a z‖ := by
  have h := norm_sub_norm_le ((3/2:ℂ)^2) (conj (a-c)*(z-c))
  have hp := mul_le_mul ha hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/4)
  rw [norm_mul, RCLike.norm_conj] at h
  have hn : ‖(3/2:ℂ)^2‖ = (9/4:ℝ) := by norm_num [norm_pow]
  rw [hn] at h
  change (3/8:ℝ) ≤ ‖(3/2:ℂ)^2-conj (a-c)*(z-c)‖
  linarith

/-- The reflected factors are nonzero on the entire outer disk. -/
theorem diskReflectedFactor_ne_zero {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    diskReflectedFactor c (3/2) a z ≠ 0 := by
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  simp only [diskReflectedFactor, hc]
  apply div_ne_zero
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8)
      (reflectedZeroDenominator_lower ha hz))
  · norm_num

/-- Exact derivative of the reflected factor. -/
theorem diskReflectedFactor_hasDeriv (c a z : ℂ) :
    HasDerivAt (diskReflectedFactor c (3/2) a) (-conj (a-c)/(3/2:ℂ)) z := by
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  convert ((hasDerivAt_const z ((3/2:ℂ)^2)).sub
    (((hasDerivAt_id z).sub_const c).const_mul (conj (a-c)))).div_const (3/2:ℂ) using 1
  · funext w
    simp [diskReflectedFactor]
  · ring

/-- The reflected logarithmic derivative is the negative correction term. -/
theorem diskReflectedFactor_logDerivative (c a z : ℂ) :
    deriv (diskReflectedFactor c (3/2) a) z / diskReflectedFactor c (3/2) a z =
      -conj (a-c)/reflectedZeroDenominator c a z := by
  rw [(diskReflectedFactor_hasDeriv c a z).deriv]
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  simp only [diskReflectedFactor, reflectedZeroDenominator, hc]
  exact div_div_div_cancel_right₀ (by norm_num : (3/2:ℂ) ≠ 0) _ _

/-- Each reflected correction is uniformly at most 5/4 on the inner unit disk. -/
theorem reflectedZeroCorrection_bound {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 1) :
    ‖conj (a-c)/reflectedZeroDenominator c a z‖ ≤ 5/4 := by
  have h := norm_sub_norm_le ((3/2:ℂ)^2) (conj (a-c)*(z-c))
  have hp := mul_le_mul ha hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/4)
  rw [norm_mul, RCLike.norm_conj] at h
  have hn : ‖(3/2:ℂ)^2‖ = (9/4:ℝ) := by norm_num [norm_pow]
  rw [hn] at h
  have hd : (1:ℝ) ≤ ‖reflectedZeroDenominator c a z‖ := by
    change (1:ℝ) ≤ ‖(3/2:ℂ)^2-conj (a-c)*(z-c)‖
    linarith
  rw [norm_div, RCLike.norm_conj]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
  linarith

/-- The complete reflected correction, retaining analytic multiplicities. -/
def reflectedZeroCorrection (S : Finset ℂ) (m : ℂ → ℕ) (c z : ℂ) : ℂ :=
  ∑ a ∈ S, (m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)

/-- The count from Pass 115 controls the entire reflected correction. -/
theorem reflectedZeroCorrection_norm_le (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 1) :
    ‖reflectedZeroCorrection S m c z‖ ≤ (5/4:ℝ)*(∑ a ∈ S, m a : ℕ) := by
  calc
    ‖reflectedZeroCorrection S m c z‖ ≤
        ∑ a ∈ S, ‖(m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (m a:ℝ)*(5/4) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (reflectedZeroCorrection_bound (hS a ha) hz)
        (Nat.cast_nonneg _)
    _ = (5/4:ℝ)*(∑ a ∈ S, m a : ℕ) := by
      rw [← Finset.sum_mul, Nat.cast_sum, mul_comm]

/-- The reflected product contributes exactly minus the finite correction. -/
theorem reflectedProduct_logDerivative (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    deriv (fun w => ∏ a ∈ S, (diskReflectedFactor c (3/2) a w)^m a) z /
        (∏ a ∈ S, (diskReflectedFactor c (3/2) a z)^m a) =
      -reflectedZeroCorrection S m c z := by
  rw [finiteProduct_pow_logDerivative S (diskReflectedFactor c (3/2)) m z
    (fun a _ => (diskReflectedFactor_differentiable c a (3/2)) z)
    (fun a ha => diskReflectedFactor_ne_zero (hS a ha) hz)]
  simp only [reflectedZeroCorrection, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_div_assoc, diskReflectedFactor_logDerivative]
  ring

end
end JacobsthalFormal
