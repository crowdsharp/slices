import JacobsthalFormal.ZetaContourRectangleV224
import JacobsthalFormal.ZetaPerronInterchangeV224
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The actual smoothed zeta integrand with its simple pole removed analytically.
The coefficient of 1/(s-1) is computed as x/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open Set Filter
open scoped Topology
noncomputable section

def perronComplexMultiplier (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*(Real.log x : ℂ))/(s*(s+1))

theorem perronComplexMultiplier_differentiableAt (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (perronComplexMultiplier x) s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hn1 : s+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  unfold perronComplexMultiplier
  have hnum : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * (Real.log x : ℂ))) s :=
    (differentiableAt_id.mul_const (Real.log x : ℂ)).cexp
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact hnum.div hden (mul_ne_zero hn hn1)

theorem perronComplexMultiplier_one {x : ℝ} (hx : 0 < x) :
    perronComplexMultiplier x 1 = (x : ℂ)/2 := by
  norm_num [perronComplexMultiplier, ← Complex.ofReal_exp, Real.exp_log hx]

theorem perronComplexMultiplier_dslope_differentiableAt (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (dslope (perronComplexMultiplier x) 1) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (perronComplexMultiplier x) {z : ℂ | 0 < z.re} :=
    fun z hz => (perronComplexMultiplier_differentiableAt x hz).differentiableWithinAt
  have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by norm_num)
  exact ((Complex.differentiableOn_dslope h1).mpr hd).differentiableAt (hopen.mem_nhds hs)

def zetaPerronFunction (x : ℝ) (s : ℂ) : ℂ :=
  zetaNegativeLogDerivative s * perronComplexMultiplier x s

def zetaPerronPoleRemoved (x : ℝ) (s : ℂ) : ℂ :=
  dslope (perronComplexMultiplier x) 1 s -
    perronComplexMultiplier x s * (deriv zetaPoleRemoved s/zetaPoleRemoved s)

theorem zetaPerronFunction_vertical (σ x t : ℝ) :
    zetaPerronFunction x (perronVertical σ t) = zetaSmoothedPerronIntegrand σ x t := rfl

/-- Analyticity across s=1 follows from the removable divided difference. -/
theorem zetaPerronPoleRemoved_differentiableAt (x : ℝ) {s : ℂ}
    (hs : 0 < s.re) (hn : zetaPoleRemoved s ≠ 0) :
    DifferentiableAt ℂ (zetaPerronPoleRemoved x) s := by
  have hg : AnalyticOnNhd ℂ zetaPoleRemoved univ :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  exact (perronComplexMultiplier_dslope_differentiableAt x hs).sub
    ((perronComplexMultiplier_differentiableAt x hs).mul
      ((hg.deriv s (mem_univ s)).differentiableAt.div (zetaPoleRemoved_differentiable s) hn))

theorem zetaPerronPoleRemoved_differentiableAt_one (x : ℝ) :
    DifferentiableAt ℂ (zetaPerronPoleRemoved x) 1 := by
  apply zetaPerronPoleRemoved_differentiableAt x (by norm_num)
  simp [zetaPoleRemoved]

/-- Exact decomposition of the actual integrand, not a presumed residue expansion. -/
theorem zetaPerronFunction_pole_decomposition {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : s ≠ 1) (hn : zetaPoleRemoved s ≠ 0) :
    zetaPerronFunction x s = ((x : ℂ)/2)/(s-1) + zetaPerronPoleRemoved x s := by
  have hz : riemannZeta s ≠ 0 := fun h => hn ((zetaPoleRemoved_zero_iff s).mpr ⟨hs,h⟩)
  have he : zetaNegativeLogDerivative s = 1/(s-1)-deriv zetaPoleRemoved s/zetaPoleRemoved s := by
    rw [zetaPoleRemoved_logDerivative hs hz]
    unfold zetaNegativeLogDerivative
    ring
  rw [zetaPerronFunction, he, zetaPerronPoleRemoved, dslope_of_ne _ hs,
    slope_def_field, perronComplexMultiplier_one hx]
  ring

/-- The pole coefficient is x/2 as a genuine punctured-neighborhood limit. -/
theorem zetaPerronFunction_residue_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s-1)*zetaPerronFunction x s) (𝓝[≠] 1) (𝓝 ((x : ℂ)/2)) := by
  have hG : zetaPoleRemoved (1 : ℂ) ≠ 0 := by simp [zetaPoleRemoved]
  have he : ∀ᶠ s in 𝓝 (1 : ℂ), zetaPoleRemoved s ≠ 0 :=
    (zetaPoleRemoved_differentiable.continuous.continuousAt).eventually_ne hG
  have hlim : Tendsto (fun s : ℂ => ((x : ℂ)/2)+(s-1)*zetaPerronPoleRemoved x s)
      (𝓝 (1 : ℂ)) (𝓝 ((x : ℂ)/2)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id.sub_const 1).mul (zetaPerronPoleRemoved_differentiableAt_one x).continuousAt)
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hsn hs
  have hs' : s ≠ 1 := hs
  rw [zetaPerronFunction_pole_decomposition hx hs' hsn]
  field_simp [sub_ne_zero.mpr hs'] <;> ring

end
end JacobsthalFormal
