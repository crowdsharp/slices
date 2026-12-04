import Goldbach.RankinUniform
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Identification of the positive Ein series with its actual interval integral.
The value of the quotient at zero is immaterial for Lebesgue integration. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace RankinSeries

def einKernelTerm (x : ℝ) (n : ℕ) : ℝ := expTerm x n/(n+1 : ℕ)
def einKernel (x : ℝ) : ℝ := ∑' n : ℕ, einKernelTerm x n

theorem einKernelTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ einKernelTerm x n := div_nonneg (expTerm_nonneg hx n) (Nat.cast_nonneg _)

theorem einKernelTerm_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    einKernelTerm x n ≤ expTerm x n := by
  apply div_le_self (expTerm_nonneg hx n)
  exact_mod_cast (show 1 ≤ n+1 by omega)

theorem einKernel_summable {x : ℝ} (hx : 0 ≤ x) : Summable (einKernelTerm x) :=
  Summable.of_nonneg_of_le (einKernelTerm_nonneg hx) (einKernelTerm_le hx)
    (Real.summable_pow_div_factorial x)

theorem mul_einKernelTerm (x : ℝ) (n : ℕ) :
    x*einKernelTerm x n = expTerm x (n+1) := by
  rw [expTerm_succ]
  unfold einKernelTerm
  ring

theorem mul_einKernel {x : ℝ} (hx : 0 ≤ x) :
    x*einKernel x = Real.exp x-1 := by
  have hsum := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 1
  change expPartial x 1 + (∑' n : ℕ, expTerm x (n+1)) = ∑' n : ℕ, expTerm x n at hsum
  rw [← exp_eq_tsum] at hsum
  simp only [expPartial, Finset.sum_range_one, expTerm, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at hsum
  rw [einKernel, ← (einKernel_summable hx).tsum_mul_left x]
  simp_rw [mul_einKernelTerm]
  exact eq_sub_of_add_eq' hsum

theorem einKernel_eq_quotient {x : ℝ} (hx : 0 < x) :
    einKernel x = (Real.exp x-1)/x := by
  apply (eq_div_iff (ne_of_gt hx)).mpr
  simpa only [mul_comm] using mul_einKernel hx.le

theorem continuous_einKernelTerm (n : ℕ) : Continuous (fun x : ℝ => einKernelTerm x n) := by
  unfold einKernelTerm expTerm
  fun_prop

theorem integral_einKernelTerm (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, einKernelTerm x n) = einTerm b n-einTerm a n := by
  simp only [einKernelTerm, expTerm, einTerm]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow]
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- The majorant is a constant exponential series on the whole interval. -/
theorem hasSum_integral_einKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun n => ∫ x in a..b, einKernelTerm x n) (∫ x in a..b, einKernel x) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => expTerm (max a b) n)
  · intro n
    exact (continuous_einKernelTerm n).aestronglyMeasurable
  · intro n
    filter_upwards with x hx
    have hx0 : 0 ≤ x := (le_min ha hb).trans hx.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (einKernelTerm_nonneg hx0 n)]
    exact (einKernelTerm_le hx0 n).trans (expTerm_mono hx0 hx.2 n)
  · filter_upwards with x hx
    exact Real.summable_pow_div_factorial (max a b)
  · exact intervalIntegrable_const
  · filter_upwards with x hx
    exact (einKernel_summable ((le_min ha hb).trans hx.1.le)).hasSum

theorem integral_einKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in a..b, einKernel x) = ein b-ein a := by
  have hi := (hasSum_integral_einKernel ha hb).tsum_eq
  simp_rw [integral_einKernelTerm] at hi
  rw [(ein_summable hb).tsum_sub (ein_summable ha)] at hi
  exact hi.symm

/-- Exact integral representation, including an endpoint at zero. -/
theorem ein_sub_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ein b-ein a = ∫ x in a..b, (Real.exp x-1)/x := by
  rw [← integral_einKernel ha hb]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  exact einKernel_eq_quotient (lt_of_le_of_lt (le_min ha hb) hx.1)

theorem ein_zero : ein 0 = 0 := by
  unfold ein einTerm expTerm
  simp

theorem ein_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    ein x = ∫ t in (0 : ℝ)..x, (Real.exp t-1)/t := by
  simpa only [ein_zero, sub_zero] using ein_sub_eq_integral (le_refl 0) hx

end RankinSeries
end Goldbach
