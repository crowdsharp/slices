import JacobsthalFormal.PerronKernelBoundsV224
import Mathlib.Analysis.MellinInversion

/-! The Mellin transform of the continuous triangular cutoff. Its explicit
transform will evaluate the previously constructed Perron kernel. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
noncomputable section

def perronTriangle (u : ℝ) : ℂ := (max (1-u) 0 : ℝ)

theorem perronTriangle_continuous : Continuous perronTriangle := by
  exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)

private theorem triangle_mellin_integrand {s : ℂ} {u : ℝ} (hu : 0 < u) :
    (u : ℂ)^(s-1) • perronTriangle u =
      (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s) u := by
  by_cases h1 : u ≤ 1
  · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu,h1⟩)]
    have hp : (u : ℂ)^(s-1)*(u : ℂ) = (u : ℂ)^s := by
      calc
        _ = (u : ℂ)^(s-1)*(u : ℂ)^(1 : ℂ) := by rw [Complex.cpow_one]
        _ = (u : ℂ)^((s-1)+1) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')).symm
        _ = _ := by rw [sub_add_cancel]
    simp only [perronTriangle, max_eq_left (sub_nonneg.mpr h1), Complex.ofReal_sub,
      Complex.ofReal_one, smul_eq_mul, mul_sub, mul_one, hp]
  · rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2)]
    simp [perronTriangle, max_eq_right (by linarith : 1-u ≤ 0)]

private theorem triangle_power_difference_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s) (Ioc (0 : ℝ) 1) := by
  have h1 : -1 < (s-1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2 : -1 < s.re := by linarith
  exact ((intervalIntegral.intervalIntegrable_cpow' h1).sub (intervalIntegral.intervalIntegrable_cpow' h2)).1

theorem perronTriangle_mellinConvergent {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent perronTriangle s := by
  have hi : Integrable ((Ioc (0 : ℝ) 1).indicator
      (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (triangle_power_difference_integrable hs)
  exact hi.integrableOn.congr_fun (fun u hu => (triangle_mellin_integrand hu).symm) measurableSet_Ioi

/-- The transform is computed from the two complex power integrals, including convergence. -/
theorem perronTriangle_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin perronTriangle s = 1/(s*(s+1)) := by
  have h1 : -1 < (s-1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2 : -1 < s.re := by linarith
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hn1 : s+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun u hu => triangle_mellin_integrand hu),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_cpow' h1) (intervalIntegral.intervalIntegrable_cpow' h2),
    integral_cpow (Or.inl h1), integral_cpow (Or.inl h2)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_add_cancel, Complex.one_cpow,
    Complex.zero_cpow hn, Complex.zero_cpow hn1, sub_zero]
  field_simp [hn, hn1] <;> ring

end
end JacobsthalFormal
