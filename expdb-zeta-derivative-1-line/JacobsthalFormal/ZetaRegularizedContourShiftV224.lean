import JacobsthalFormal.PerronPoleRemovalV224
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

/-! Cauchy-Goursat on the actual finite-height zero-free rectangle. The pole-
removed zeta Perron integrand is holomorphic on the whole closed rectangle. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
open scoped Interval
noncomputable section

def perronRectangleBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ r in a..b, f (perronVertical r (-T))) - (∫ r in a..b, f (perronVertical r T)) +
    Complex.I*(∫ t in -T..T, f (perronVertical b t)) -
    Complex.I*(∫ t in -T..T, f (perronVertical a t))

theorem zetaPerronPoleRemoved_differentiableOn_rectangle (x σ T : ℝ) :
    DifferentiableOn ℂ (zetaPerronPoleRemoved x) (zetaContourRectangle σ T) := by
  intro s hs
  exact (zetaPerronPoleRemoved_differentiableAt x (zetaContourRectangle_re_pos hs)
    (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)).differentiableWithinAt

/-- A genuine boundary-integral identity for the constructed analytic function. -/
theorem zetaPerronPoleRemoved_rectangle_boundary (x : ℝ) {σ T : ℝ}
    (hσ : 1 < σ) (hT : 0 ≤ T) :
    perronRectangleBoundary (zetaPerronPoleRemoved x) (zetaContourLeft T) σ T = 0 := by
  have ha : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have ht : -T ≤ T := by linarith
  have hd : DifferentiableOn ℂ (zetaPerronPoleRemoved x)
      ([[zetaContourLeft T, σ]] ×ℂ [[-T,T]]) := by
    simpa only [uIcc_of_le ha, uIcc_of_le ht, zetaContourRectangle] using
      zetaPerronPoleRemoved_differentiableOn_rectangle x σ T
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (zetaPerronPoleRemoved x) (perronVertical (zetaContourLeft T) (-T)) (perronVertical σ T)
    (by simpa only [perronVertical_re, perronVertical_im] using hd)
  simp only [perronVertical_re, perronVertical_im, smul_eq_mul] at h
  simpa only [perronRectangleBoundary, perronVertical] using h

/-- Exact finite-height shift, with the horizontal contributions and their signs retained. -/
theorem zetaPerronPoleRemoved_vertical_shift (x : ℝ) {σ T : ℝ}
    (hσ : 1 < σ) (hT : 0 ≤ T) :
    (∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical (zetaContourLeft T) t)) +
        Complex.I * ((∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r (-T))) -
          ∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r T)) := by
  have h := zetaPerronPoleRemoved_rectangle_boundary x hσ hT
  unfold perronRectangleBoundary at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  linear_combination h

private theorem rectangle_vertical_mem {σ T r t : ℝ}
    (hr : r ∈ Icc (zetaContourLeft T) σ) (ht : t ∈ Icc (-T) T) :
    perronVertical r t ∈ zetaContourRectangle σ T := by
  constructor
  · change (perronVertical r t).re ∈ Icc (zetaContourLeft T) σ
    simpa only [perronVertical_re] using hr
  · change (perronVertical r t).im ∈ Icc (-T) T
    simpa only [perronVertical_im] using ht

/-- The original integrand minus its computed pole term agrees with the analytic
extension on every boundary side. This does not assign a value to the pole integral. -/
theorem zetaPerron_corrected_rectangle_boundary {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    perronRectangleBoundary (fun s => zetaPerronFunction x s - ((x : ℂ)/2)/(s-1))
      (zetaContourLeft T) σ T = 0 := by
  have ha : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have ht : -T ≤ T := by linarith
  have he : ∀ s ∈ zetaContourRectangle σ T, s ≠ 1 →
      zetaPerronFunction x s - ((x : ℂ)/2)/(s-1) = zetaPerronPoleRemoved x s := by
    intro s hs hn
    rw [zetaPerronFunction_pole_decomposition hx hn (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)]
    ring
  have hhor : ∀ t ∈ ({-T,T} : Set ℝ),
      (∫ r in zetaContourLeft T..σ,
        zetaPerronFunction x (perronVertical r t)-((x : ℂ)/2)/(perronVertical r t-1)) =
      ∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r t) := by
    intro t hmem
    have htt : t ∈ Icc (-T) T := by rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff]
    have htn : t ≠ 0 := by rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff, ne_of_gt hT]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ha] at hr
    apply he _ (rectangle_vertical_mem hr htt)
    intro h
    have := congrArg Complex.im h
    exact htn (by simpa using this)
  have hver : ∀ r ∈ ({zetaContourLeft T,σ} : Set ℝ),
      (∫ t in -T..T,
        zetaPerronFunction x (perronVertical r t)-((x : ℂ)/2)/(perronVertical r t-1)) =
      ∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical r t) := by
    intro r hmem
    have hrr : r ∈ Icc (zetaContourLeft T) σ := by
      rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff]
    have hrn : r ≠ 1 := by
      rcases hmem with h|h
      · exact h ▸ (zetaContourLeft_lt_one T).ne
      · exact (Set.mem_singleton_iff.mp h) ▸ hσ.ne'
    apply intervalIntegral.integral_congr
    intro t htm
    rw [uIcc_of_le ht] at htm
    apply he _ (rectangle_vertical_mem hrr htm)
    intro h
    have := congrArg Complex.re h
    exact hrn (by simpa using this)
  unfold perronRectangleBoundary
  rw [hhor (-T) (by simp), hhor T (by simp), hver σ (by simp), hver (zetaContourLeft T) (by simp)]
  exact zetaPerronPoleRemoved_rectangle_boundary x hσ hT.le

end
end JacobsthalFormal
