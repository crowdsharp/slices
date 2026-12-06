import JacobsthalFormal.ReflectedLogDerivativeV224

/-! The entire function obtained by reflecting every zero in the radius-5/4 disk.
It is zero-free on that disk and retains the proved outer growth bound. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators
noncomputable section

/-- The entire quotient after removing the complete inner zero set. -/
def zetaZeroQuotient (c : ℂ) : ℂ → ℂ := (zetaDiskZeros_factor c (5/4)).choose

/-- The chosen quotient has the proved complete finite factorization properties. -/
theorem zetaZeroQuotient_spec (c : ℂ) :
    Differentiable ℂ (zetaZeroQuotient c) ∧
    (∀ z ∈ closedBall c (5/4), zetaZeroQuotient c z ≠ 0) ∧
    ∀ z, zetaPoleRemoved z =
      (∏ a ∈ zetaDiskZeros c (5/4), (z-a)^zetaZeroMultiplicity a)*zetaZeroQuotient c z :=
  (zetaDiskZeros_factor c (5/4)).choose_spec

/-- The reflected factors, with the same multiplicities as the original zeros. -/
def zetaReflectedProduct (c z : ℂ) : ℂ :=
  ∏ a ∈ zetaDiskZeros c (5/4),
    (diskReflectedFactor c (3/2) a z)^zetaZeroMultiplicity a

/-- The entire reflected function used for the analytic remainder. -/
def zetaReflectedFunction (c z : ℂ) : ℂ :=
  zetaZeroQuotient c z*zetaReflectedProduct c z

/-- The reflected product is entire. -/
theorem zetaReflectedProduct_differentiable (c : ℂ) :
    Differentiable ℂ (zetaReflectedProduct c) :=
  Differentiable.fun_finsetProd (fun a _ =>
    (diskReflectedFactor_differentiable c a (3/2)).pow (zetaZeroMultiplicity a))

/-- None of the reflected factors vanishes in the outer disk. -/
theorem zetaReflectedProduct_ne_zero {c z : ℂ} (hz : z ∈ closedBall c (3/2)) :
    zetaReflectedProduct c z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact pow_ne_zero _ (diskReflectedFactor_ne_zero
    (mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1)
    (mem_closedBall_iff_norm.mp hz))

/-- Reflection gives an entire function. -/
theorem zetaReflectedFunction_differentiable (c : ℂ) :
    Differentiable ℂ (zetaReflectedFunction c) :=
  (zetaZeroQuotient_spec c).1.mul (zetaReflectedProduct_differentiable c)

/-- All inner zeros have genuinely been removed, including boundary zeros. -/
theorem zetaReflectedFunction_ne_zero {c z : ℂ} (hz : z ∈ closedBall c (5/4)) :
    zetaReflectedFunction c z ≠ 0 := by
  exact mul_ne_zero ((zetaZeroQuotient_spec c).2.1 z hz)
    (zetaReflectedProduct_ne_zero (closedBall_subset_closedBall (by norm_num) hz))

/-- On the outer circle the norm is exactly that of the original G. -/
theorem zetaReflectedFunction_boundary_norm {c z : ℂ} (hz : z ∈ sphere c (3/2)) :
    ‖zetaReflectedFunction c z‖ = ‖zetaPoleRemoved z‖ := by
  rw [(zetaZeroQuotient_spec c).2.2 z]
  simp only [zetaReflectedFunction, zetaReflectedProduct, norm_mul, norm_prod, norm_pow]
  have hp : (∏ a ∈ zetaDiskZeros c (5/4),
      ‖diskReflectedFactor c (3/2) a z‖^zetaZeroMultiplicity a) =
      ∏ a ∈ zetaDiskZeros c (5/4), ‖z-a‖^zetaZeroMultiplicity a := by
    apply Finset.prod_congr rfl
    intro a _
    rw [diskReflectedFactor_norm (by norm_num) (mem_sphere_iff_norm.mp hz)]
  rw [hp, mul_comm]

/-- The center value is not decreased by reflecting inner zeros. -/
theorem zetaReflectedFunction_center_ge (c : ℂ) :
    ‖zetaPoleRemoved c‖ ≤ ‖zetaReflectedFunction c c‖ := by
  rw [(zetaZeroQuotient_spec c).2.2 c]
  simp only [zetaReflectedFunction, zetaReflectedProduct, norm_mul, norm_prod, norm_pow,
    diskReflectedFactor_center (by norm_num : (0:ℝ)<3/2)]
  rw [mul_comm ‖zetaZeroQuotient c c‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (norm_nonneg _) _)
  intro a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_sub_rev]
  exact (mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1).trans
    (by norm_num)

/-- The actual reflected function inherits the explicit growth bound on the full outer disk. -/
theorem zetaReflectedFunction_disk_upper (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤ 1+3*(|t|+3)*(|t|+4) := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (zetaReflectedFunction_differentiable _).differentiableOn.diffContOnCl
  · rw [frontier_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    intro w hw
    rw [zetaReflectedFunction_boundary_norm hw]
    exact zetaPoleRemoved_disk_upper t (sphere_subset_closedBall hw)
  · rwa [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]

/-- Its center lower bound is uniform at every real height. -/
theorem zetaReflectedFunction_center_lower (t : ℝ) :
    (1/2:ℝ) ≤ ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) ((2:ℂ)+Complex.I*t)‖ :=
  (zetaPoleRemoved_disk_center_lower t).trans (zetaReflectedFunction_center_ge _)

end
end JacobsthalFormal
