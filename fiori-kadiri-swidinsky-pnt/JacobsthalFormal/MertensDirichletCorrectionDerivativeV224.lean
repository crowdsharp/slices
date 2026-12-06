import JacobsthalFormal.MertensWeightedCorrectionV224
import JacobsthalFormal.MertensDirichletCorrectionV224
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Differentiating the actual infinite Euler correction with a uniform,
summable derivative majorant, including its right-hand boundary value. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

def mertensDirichletWeightedCorrection (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ)*((p:ℝ)^(-s))^2/(1-(p:ℝ)^(-s)) else 0

theorem mertensDirichletWeightedCorrection_one (p : ℕ) :
    mertensDirichletWeightedCorrection 1 p = mertensWeightedCorrection p := by
  unfold mertensDirichletWeightedCorrection mertensWeightedCorrection
  split_ifs with hp
  · have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hpm : (p:ℝ)-1 ≠ 0 := by linarith
    rw [Real.rpow_neg_one]
    field_simp
    <;> ring
  · rfl

theorem mertensDirichletWeightedCorrection_bounds {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 ≤ mertensDirichletWeightedCorrection s p ∧
    mertensDirichletWeightedCorrection s p ≤ mertensWeightedCorrection p := by
  unfold mertensDirichletWeightedCorrection mertensWeightedCorrection
  split_ifs with hp
  · have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hpm : (p:ℝ)-1 ≠ 0 := by linarith
    have h := mertens_prime_rpow_bounds hs hp
    have hlog := (Real.log_pos hp1).le
    have hden : 0 < 1-1/(p:ℝ) := by linarith [h.2.2]
    have hden' : 0 < 1-(p:ℝ)^(-s) := by linarith [h.2.1]
    constructor
    · exact div_nonneg (mul_nonneg hlog (sq_nonneg _)) hden'.le
    · calc
        _ ≤ Real.log (p:ℝ)*(1/(p:ℝ))^2/(1-(p:ℝ)^(-s)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ h.1 (by positivity)).mpr h.2.1) hlog) hden'.le
        _ ≤ Real.log (p:ℝ)*(1/(p:ℝ))^2/(1-1/(p:ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hlog (sq_nonneg _)) hden
            (by linarith [h.2.1])
        _ = _ := by field_simp <;> ring
  · exact ⟨le_rfl,le_rfl⟩

theorem mertensDirichletWeightedCorrection_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (mertensDirichletWeightedCorrection s) :=
  Summable.of_nonneg_of_le (fun p => (mertensDirichletWeightedCorrection_bounds hs p).1)
    (fun p => (mertensDirichletWeightedCorrection_bounds hs p).2)
    mertensWeightedCorrection_summable

theorem mertensDirichletWeightedCorrection_continuousOn (p : ℕ) :
    ContinuousOn (fun s => mertensDirichletWeightedCorrection s p) (Ici 1) := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hc : Continuous (fun s : ℝ => (p:ℝ)^(-s)) :=
      continuous_const.rpow continuous_id.neg (fun _ => Or.inl hp0.ne')
    simp only [mertensDirichletWeightedCorrection, if_pos hp]
    exact (continuousOn_const.mul (hc.continuousOn.pow 2)).div
      (continuousOn_const.sub hc.continuousOn) (fun s hs => by
        have h := mertens_prime_rpow_bounds hs hp
        exact ne_of_gt (show 0 < 1-(p:ℝ)^(-s) by linarith [h.2.1,h.2.2]))
  · simpa only [mertensDirichletWeightedCorrection, if_neg hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ici 1))

theorem mertensDirichletWeightedCorrection_tsum_continuousOn :
    ContinuousOn (fun s : ℝ => ∑' p, mertensDirichletWeightedCorrection s p) (Ici 1) := by
  apply continuousOn_tsum mertensDirichletWeightedCorrection_continuousOn
    mertensWeightedCorrection_summable
  intro p s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mertensDirichletWeightedCorrection_bounds hs p).1]
  exact (mertensDirichletWeightedCorrection_bounds hs p).2

/-- Exact derivative of a single prime correction, including at s=1. -/
theorem mertensDirichletCorrection_hasDeriv {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    HasDerivAt (fun x => mertensDirichletCorrection x p)
      (-mertensDirichletWeightedCorrection s p) s := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hb := mertens_prime_rpow_bounds hs hp
    have hden : 1-(p:ℝ)^(-s) ≠ 0 := by linarith [hb.2.1,hb.2.2]
    have hx : HasDerivAt (fun x : ℝ => (p:ℝ)^(-x))
        (-((p:ℝ)^(-s)*Real.log (p:ℝ))) s := by
      convert (hasDerivAt_const s (p:ℝ)).rpow (hasDerivAt_id s).neg hp0 using 1 <;>
        simp only [zero_mul, neg_mul, one_mul, zero_add, Pi.neg_apply, id_eq]
    simp only [mertensDirichletCorrection, mertensDirichletWeightedCorrection, if_pos hp]
    convert (((hx.const_sub 1).log hden).neg).sub hx using 1
    field_simp
    <;> ring
  · simpa only [mertensDirichletCorrection, mertensDirichletWeightedCorrection,
      if_neg hp, neg_zero] using hasDerivAt_const s (0:ℝ)

/-- Termwise differentiation of the actual infinite series is justified by
the summable weighted correction, not postulated as an analytic input. -/
theorem mertensDirichletCorrection_tsum_hasDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun x : ℝ => ∑' p, mertensDirichletCorrection x p)
      (-(∑' p, mertensDirichletWeightedCorrection s p)) s := by
  have h := hasDerivAt_tsum_of_isPreconnected mertensWeightedCorrection_summable
    isOpen_Ioi (convex_Ioi (1:ℝ)).isPreconnected
    (fun p y hy => mertensDirichletCorrection_hasDeriv hy.le p)
    (fun p y hy => by
      rw [norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (mertensDirichletWeightedCorrection_bounds hy.le p).1]
      exact (mertensDirichletWeightedCorrection_bounds hy.le p).2)
    (show (2:ℝ) ∈ Ioi 1 by norm_num)
    (mertensDirichletCorrection_summable (by norm_num : (1:ℝ) ≤ 2)) hs
  simpa only [tsum_neg] using h

/-- The derivative tends to the negative higher-prime-power correction. -/
theorem mertensDirichletCorrection_deriv_tendsto_one :
    Tendsto (fun s : ℝ => deriv (fun x : ℝ => ∑' p, mertensDirichletCorrection x p) s)
      (𝓝[>] 1) (𝓝 (-(∑' p : ℕ, mertensWeightedCorrection p))) := by
  have h := ((mertensDirichletWeightedCorrection_tsum_continuousOn.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self).neg
  change Tendsto (fun s : ℝ => -(∑' p, mertensDirichletWeightedCorrection s p))
    (𝓝[>] 1) (𝓝 (-(∑' p, mertensDirichletWeightedCorrection 1 p))) at h
  simp only [mertensDirichletWeightedCorrection_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mertensDirichletCorrection_tsum_hasDeriv hs).deriv.symm


/-- The infinite correction is differentiable from the right at s=1 itself. -/
theorem mertensDirichletCorrection_tsum_hasDerivWithinAt_one :
    HasDerivWithinAt (fun s : ℝ => ∑' p, mertensDirichletCorrection s p)
      (-(∑' p : ℕ, mertensWeightedCorrection p)) (Ici 1) 1 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 1)
  · intro s hs
    exact (mertensDirichletCorrection_tsum_hasDeriv hs).differentiableAt.differentiableWithinAt
  · exact (mertensDirichletCorrection_tsum_continuousOn.continuousWithinAt
      (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  · exact self_mem_nhdsWithin
  · exact mertensDirichletCorrection_deriv_tendsto_one

/-- A uniform quantitative bound on the nonlinear correction's change from
its boundary value. This does not estimate the unsmoothed prime sum. -/
theorem mertensDirichletCorrection_boundary_lipschitz {s : ℝ} (hs : 1 ≤ s) :
    |(∑' p, mertensDirichletCorrection s p) -
      (Real.eulerMascheroniConstant-mertensPrimeConstant)| ≤ (847/1000)*(s-1) := by
  have hf : ∀ x ∈ Icc (1:ℝ) s,
      HasDerivWithinAt (fun y : ℝ => ∑' p, mertensDirichletCorrection y p)
        (-(∑' p, mertensDirichletWeightedCorrection x p)) (Icc 1 s) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with he | he
    · subst x
      have h := mertensDirichletCorrection_tsum_hasDerivWithinAt_one.mono
        (show Icc (1:ℝ) s ⊆ Ici 1 from Icc_subset_Ici_self)
      simpa only [mertensDirichletWeightedCorrection_one] using h
    · exact (mertensDirichletCorrection_tsum_hasDeriv he).hasDerivWithinAt
  have hb : ∀ x ∈ Ico (1:ℝ) s,
      ‖-(∑' p, mertensDirichletWeightedCorrection x p)‖ ≤ (847/1000:ℝ) := by
    intro x hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg
      (fun p => (mertensDirichletWeightedCorrection_bounds hx.1 p).1))]
    exact ((mertensDirichletWeightedCorrection_summable hx.1).tsum_le_tsum
      (fun p => (mertensDirichletWeightedCorrection_bounds hx.1 p).2)
      mertensWeightedCorrection_summable).trans mertensWeightedCorrection_tsum_upper
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb s ⟨hs,le_rfl⟩
  simpa only [Real.norm_eq_abs, mertensDirichletCorrection_one,
    mertensPrimeConstant, sub_sub_cancel] using h

end
end JacobsthalFormal
