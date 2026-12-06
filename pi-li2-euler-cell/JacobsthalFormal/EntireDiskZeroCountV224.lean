import JacobsthalFormal.EntireFiniteFactorV224
import Mathlib.Analysis.Complex.AbsMax

/-! A finite Blaschke-product argument gives an explicit Jensen-type bound.
No zero-free boundary is required: only a finite set of inner zeros is removed. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The reflected linear zero factor, normalized on the outer circle. -/
def diskReflectedFactor (c : ℂ) (R : ℝ) (a z : ℂ) : ℂ :=
  ((R:ℂ)^2-conj (a-c)*(z-c))/(R:ℂ)

/-- Reflection preserves the norm of the original zero factor on the outer circle. -/
theorem diskReflectedFactor_norm {c a z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ‖z-c‖ = R) : ‖diskReflectedFactor c R a z‖ = ‖z-a‖ := by
  have he : (R:ℂ)^2-conj (a-c)*(z-c) = (z-c)*conj (z-a) := by
    have hzz : (z-c)*conj (z-c) = (R:ℂ)^2 := by
      simpa only [hz] using Complex.mul_conj' (z-c)
    rw [← hzz, show z-a = (z-c)-(a-c) by ring, map_sub]
    simp only [map_sub]
    ring
  rw [diskReflectedFactor, he, norm_div, norm_mul, RCLike.norm_conj, hz,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_div_cancel_left₀ _ hR.ne'

/-- At the center the reflected factor has norm R. -/
theorem diskReflectedFactor_center {c a : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖diskReflectedFactor c R a c‖ = R := by
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp [diskReflectedFactor, pow_two, hRc, abs_of_pos hR]

/-- A reflected factor is entire in its evaluation variable. -/
theorem diskReflectedFactor_differentiable (c a : ℂ) (R : ℝ) :
    Differentiable ℂ (diskReflectedFactor c R a) := by
  exact ((differentiable_const ((R:ℂ)^2)).sub
    ((differentiable_id.sub_const c).const_mul (conj (a-c)))).div_const (R:ℂ)

/-- Center/outer-circle inequality for any finite collection of full zero factors. -/
theorem entire_finite_zero_product_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (S : Finset ℂ) (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖f c‖ * R^(∑ a ∈ S, entireMultiplicity f hf a) ≤
      M * ∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a := by
  classical
  obtain ⟨g, hg, _, he⟩ := entire_finite_factor S hf hne
  let H : ℂ → ℂ := fun z => g z *
    ∏ a ∈ S, (diskReflectedFactor c R a z)^entireMultiplicity f hf a
  have hH : Differentiable ℂ H := hg.mul (Differentiable.fun_finsetProd
    (fun a _ => (diskReflectedFactor_differentiable c a R).pow _))
  have hnorm : ∀ z ∈ sphere c R, ‖H z‖ = ‖f z‖ := by
    intro z hz
    rw [he z]
    simp only [H, entireZeroProduct, norm_mul, norm_prod, norm_pow]
    have hp : (∏ a ∈ S, ‖diskReflectedFactor c R a z‖^entireMultiplicity f hf a) =
        ∏ a ∈ S, ‖z-a‖^entireMultiplicity f hf a := by
      apply Finset.prod_congr rfl
      intro a _
      rw [diskReflectedFactor_norm hR (mem_sphere_iff_norm.mp hz)]
    rw [hp, mul_comm]
  have hb : ‖H c‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hH.differentiableOn.diffContOnCl
    · rw [frontier_ball c hR.ne']
      intro z hz
      rw [hnorm z hz]
      exact hM z hz
    · rw [closure_ball c hR.ne']
      exact mem_closedBall_self hR.le
  have hcenter : ‖H c‖ = ‖g c‖ * R^(∑ a ∈ S, entireMultiplicity f hf a) := by
    simp only [H, norm_mul, norm_prod, norm_pow, diskReflectedFactor_center hR]
    rw [Finset.prod_pow_eq_pow_sum]
  have hfc : ‖f c‖ = (∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a) * ‖g c‖ := by
    rw [he c]
    simp only [entireZeroProduct, norm_mul, norm_prod, norm_pow]
  rw [hcenter] at hb
  rw [hfc]
  have hp0 : 0 ≤ ∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a :=
    Finset.prod_nonneg (fun a _ => pow_nonneg (norm_nonneg _) _)
  simpa only [mul_assoc, mul_comm M] using mul_le_mul_of_nonneg_left hb hp0

/-- Explicit bound for a finite multiplicity count in a smaller closed disk. -/
theorem entire_disk_zero_count_power {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (c : ℂ) {r R L M : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hL : 0 < L) (hcenter : L ≤ ‖f c‖)
    (hS : ∀ a ∈ S, a ∈ closedBall c r)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    (R/r)^(∑ a ∈ S, entireMultiplicity f hf a) ≤ M/L := by
  have hne : ∃ z, f z ≠ 0 := ⟨c, norm_pos_iff.mp (hL.trans_le hcenter)⟩
  have h := entire_finite_zero_product_bound hf hne S c hR hM
  have hM0 : 0 ≤ M := by
    have hz : c+(R:ℂ) ∈ sphere c R := by
      simp [mem_sphere_iff_norm, abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hz)
  have hp : (∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a) ≤
      r^(∑ a ∈ S, entireMultiplicity f hf a) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (norm_nonneg _) _)
    intro a ha
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_sub_rev]
    exact mem_closedBall_iff_norm.mp (hS a ha)
  have hfinal : L*R^(∑ a ∈ S, entireMultiplicity f hf a) ≤
      M*r^(∑ a ∈ S, entireMultiplicity f hf a) :=
    (mul_le_mul_of_nonneg_right hcenter (pow_nonneg hR.le _)).trans
      (h.trans (mul_le_mul_of_nonneg_left hp hM0))
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hr _) hL).mpr
  simpa only [mul_comm L] using hfinal

/-- Logarithmic local zero count, with every zero counted by its analytic order. -/
theorem entire_disk_zero_count_log {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (c : ℂ) {r R L M : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hL : 0 < L) (hcenter : L ≤ ‖f c‖)
    (hS : ∀ a ∈ S, a ∈ closedBall c r)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    (∑ a ∈ S, entireMultiplicity f hf a : ℕ)*Real.log (R/r) ≤ Real.log (M/L) := by
  have h := entire_disk_zero_count_power hf S c hr hR hL hcenter hS hM
  have hl := Real.log_le_log (pow_pos (div_pos hR hr) _) h
  simpa only [Real.log_pow] using hl

end
end JacobsthalFormal
