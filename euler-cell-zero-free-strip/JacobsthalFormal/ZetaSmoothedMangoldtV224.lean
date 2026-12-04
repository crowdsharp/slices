import JacobsthalFormal.PerronKernelEvaluationV224
import JacobsthalFormal.PerronTruncationV224

/-! The Perron integral is identified with the actual finite smoothed Mangoldt
sum. The integral is therefore real, independent of the integration abscissa,
and has the previously proved explicit finite-height error. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def smoothedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n * (1-(n : ℝ)/x)

theorem zetaPerron_kernel_term_of_le {σ x : ℝ} (hσ : 1 ≤ σ)
    {n : ℕ} (hnx : (n : ℝ) ≤ x) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) =
      ((ArithmeticFunction.vonMangoldt n * (1-(n : ℝ)/x) : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [smoothedPerronKernel_eq_one_sub_inv hσ ((one_le_div hnR).mpr hnx), inv_div]
  push_cast
  rfl

theorem zetaPerron_kernel_term_of_lt {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    {n : ℕ} (hxn : x < n) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) = 0 := by
  have hnR : (0 : ℝ) < n := hx.trans hxn
  rw [smoothedPerronKernel_eq_zero hσ (div_pos hx hnR) ((div_le_one hnR).mpr hxn.le), mul_zero]

/-- Exact infinite-height Perron formula for the finite, linearly smoothed sum. -/
theorem zetaSmoothedPerron_eq_smoothedMangoldtSum {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x = (smoothedMangoldtSum x : ℂ) := by
  rw [zetaSmoothedPerron_eq_kernel_series hσ hx]
  have hz : ∀ n ∉ Finset.range (⌊x⌋₊+1),
      (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) = 0 := by
    intro n hn
    have hn' : ⌊x⌋₊ < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    exact zetaPerron_kernel_term_of_lt hσ.le hx (Nat.lt_of_floor_lt hn')
  rw [tsum_eq_sum hz, smoothedMangoldtSum]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast] using
    zetaPerron_kernel_term_of_le hσ.le ((Nat.le_floor_iff hx.le).mp hn')

theorem zetaSmoothedPerron_abscissa_independent {σ τ x : ℝ}
    (hσ : 1 < σ) (hτ : 1 < τ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x = zetaSmoothedPerronIntegral τ x := by
  rw [zetaSmoothedPerron_eq_smoothedMangoldtSum hσ hx,
    zetaSmoothedPerron_eq_smoothedMangoldtSum hτ hx]

theorem smoothedMangoldtSum_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ smoothedMangoldtSum x := by
  apply Finset.sum_nonneg
  intro n hn
  have hnx : (n : ℝ) ≤ x :=
    (Nat.le_floor_iff hx.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr ((div_le_one hx).mpr hnx))

/-- The truncation estimate now approximates a finite arithmetic sum. -/
theorem smoothedMangoldtSum_perron_approximation {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ) - zetaSmoothedPerronTruncated σ x T‖ ≤
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  rw [← zetaSmoothedPerron_eq_smoothedMangoldtSum hσ hx]
  exact zetaSmoothedPerron_truncation_explicit hσ hx hT

end
end JacobsthalFormal
