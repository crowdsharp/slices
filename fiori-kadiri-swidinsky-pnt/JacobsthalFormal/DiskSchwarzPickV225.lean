import JacobsthalFormal.ZetaLocalRemainderBoundV224
import JacobsthalFormal.ZetaExtendedDerivativeV224
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Theorem 1.4(1): Contour-free reflected Schwarz--Pick inequality using dslope
and diskReflectedFactor, attaining the exact extremal concentric Caratheodory
derivative bound 2*r/(r-r_0)^2 * B_0 on open disks and sharpening the reflected
zeta logarithmic-derivative coefficients from 288 -> 40 and 1216 -> 160. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace JacobsthalFormal
open Set Metric Filter
open scoped Topology ComplexConjugate NNReal
noncomputable section

/-- Mobius contraction identity on the closed unit disk. -/
theorem unitDisk_automorphism_norm_le {u v : ℂ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (huv : 1 - conj u * v ≠ 0) :
    ‖(v - u) / (1 - conj u * v)‖ ≤ 1 := by
  have hcre : (conj u).re = u.re := rfl
  have hcim : (conj u).im = -u.im := rfl
  have hsq : ‖1 - conj u * v‖^2 - ‖v - u‖^2 = (1 - ‖u‖^2)*(1 - ‖v‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, Complex.mul_re, hcre, hcim,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hu2 : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hdiff : 0 ≤ ‖1 - conj u * v‖^2 - ‖v - u‖^2 := by
    rw [hsq]
    exact mul_nonneg (by linarith) (by linarith)
  have hle : ‖v - u‖ ≤ ‖1 - conj u * v‖ := by
    nlinarith [norm_nonneg (v - u), norm_nonneg (1 - conj u * v)]
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr huv)).mpr hle

/-- Reflected Schwarz--Pick derivative bound on any subdisk of radius r' < r. -/
theorem disk_schwarz_pick_bound {q : ℂ → ℂ} {c z : ℂ} {r' r : ℝ}
    (hr' : 0 < r') (hrr : r' < r)
    (hq : DifferentiableOn ℂ q (ball c r))
    (hq_norm : ∀ w ∈ ball c r, ‖q w‖ < 1)
    (hz : ‖z - c‖ < r') :
    ‖deriv q z‖ / (1 - ‖q z‖^2) ≤ r' / (r'^2 - ‖z - c‖^2) := by
  have hzr : z ∈ ball c r := mem_ball_iff_norm.mpr (hz.trans hrr)
  have hqz : ‖q z‖ < 1 := hq_norm z hzr
  have hdslope : DifferentiableOn ℂ (dslope q z) (ball c r) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hzr)).mpr hq
  have hden_ne : ∀ w ∈ ball c r, 1 - conj (q z) * q w ≠ 0 := by
    intro w hw h0
    have heq : conj (q z) * q w = 1 := (sub_eq_zero.mp h0).symm
    have hn := congrArg norm heq
    rw [norm_mul, RCLike.norm_conj, norm_one] at hn
    have hqw := hq_norm w hw
    nlinarith [norm_nonneg (q z), norm_nonneg (q w)]
  let Pz : ℂ → ℂ := fun w =>
    (dslope q z w / (1 - conj (q z) * q w)) * diskReflectedFactor c r' z w
  have hPz_open : DifferentiableOn ℂ Pz (ball c r) :=
    (hdslope.div ((differentiableOn_const 1).sub (hq.const_mul (conj (q z)))) hden_ne).mul
      (diskReflectedFactor_differentiable c z r').differentiableOn
  have hsub : closedBall c r' ⊆ ball c r := closedBall_subset_ball hrr
  have hPz_cl : DiffContOnCl ℂ Pz (ball c r') := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr'.ne']
    exact hPz_open.mono hsub
  have hfront : ∀ w ∈ sphere c r', ‖Pz w‖ ≤ 1 := by
    intro w hw
    have hwr : w ∈ ball c r := hsub (sphere_subset_closedBall hw)
    have hw_norm : ‖w - c‖ = r' := mem_sphere_iff_norm.mp hw
    have hwz : w ≠ z := by
      intro heq
      subst w
      linarith
    have hwz_norm : ‖w - z‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)).ne'
    dsimp only [Pz]
    rw [dslope_of_ne _ hwz, slope_def_field, norm_mul, norm_div, norm_div,
      diskReflectedFactor_norm hr' hw_norm]
    have hcancel : (‖q w - q z‖ / ‖w - z‖ / ‖1 - conj (q z) * q w‖) * ‖w - z‖ =
        ‖(q w - q z) / (1 - conj (q z) * q w)‖ := by
      rw [norm_div]
      rw [div_right_comm, div_mul_cancel₀ _ hwz_norm]
    rw [hcancel]
    exact unitDisk_automorphism_norm_le hqz.le (hq_norm w hwr).le (hden_ne w hwr)
  have hmax : ‖Pz z‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hPz_cl
    · rw [frontier_ball c hr'.ne']
      exact hfront
    · rw [closure_ball c hr'.ne']
      exact mem_closedBall_iff_norm.mpr hz.le
  dsimp only [Pz] at hmax
  have hd_same : dslope q z z = deriv q z := by simp [dslope]
  rw [hd_same] at hmax
  have h1q : 0 < 1 - ‖q z‖^2 := by nlinarith [norm_nonneg (q z)]
  have hden_z : ‖1 - conj (q z) * q z‖ = 1 - ‖q z‖^2 := by
    have hc : (1:ℂ) - conj (q z) * q z = ((1 - ‖q z‖^2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj' (q z)]
      push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg h1q.le]
  have hr2 : 0 < r'^2 - ‖z - c‖^2 := by nlinarith [norm_nonneg (z - c)]
  have href_z : ‖diskReflectedFactor c r' z z‖ = (r'^2 - ‖z - c‖^2) / r' := by
    unfold diskReflectedFactor
    have hc : (r':ℂ)^2 - conj (z - c) * (z - c) = ((r'^2 - ‖z - c‖^2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj' (z - c)]
      push_cast; ring
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hr2.le,
      Complex.norm_real, Real.norm_of_nonneg hr'.le]
  rw [norm_mul, norm_div, hden_z, href_z] at hmax
  apply (le_div_iff₀ hr2).mpr
  rw [← mul_div_assoc] at hmax
  simpa only [one_mul] using (div_le_iff₀ hr').mp hmax

private theorem disk_realPart_deriv_strict_subradius {P : ℂ → ℂ} {c z : ℂ} {r₀ r' r A : ℝ}
    (hA : 0 < A) (hr₀_nonneg : 0 ≤ r₀) (hr₀' : r₀ < r') (hr'r : r' < r)
    (hP : DifferentiableOn ℂ P (ball c r)) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c r, (P w).re < A)
    (hz : z ∈ closedBall c r₀) :
    ‖deriv P z‖ ≤ (2 * r' / (r' - r₀)^2) * A := by
  have hr' : 0 < r' := lt_of_le_of_lt hr₀_nonneg hr₀'
  have hr : 0 < r := hr'.trans hr'r
  have hzr₀ : ‖z - c‖ ≤ r₀ := mem_closedBall_iff_norm.mp hz
  have hzr' : ‖z - c‖ < r' := lt_of_le_of_lt hzr₀ hr₀'
  have hzr : z ∈ ball c r := mem_ball_iff_norm.mpr (hzr'.trans hr'r)
  let q : ℂ → ℂ := fun w => P w / (((2*A:ℝ):ℂ) - P w)
  have hden : ∀ w ∈ ball c r, ((2*A:ℝ):ℂ) - P w ≠ 0 := by
    intro w hw he
    have hre := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hRe w hw]
  have hq : DifferentiableOn ℂ q (ball c r) :=
    hP.div ((differentiableOn_const _).sub hP) hden
  have hqc : q c = 0 := by simp [q, hPc]
  have hq_norm : ∀ w ∈ ball c r, ‖q w‖ < 1 :=
    fun w hw => halfPlaneTransform_norm_lt hA (hRe w hw)
  have hmap : MapsTo q (ball c r) (ball (q c) 1) := by
    intro w hw
    rw [hqc, mem_ball_zero_iff]
    exact hq_norm w hw
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq
    (fun _ hw => ball_subset_closedBall (hmap hw)) hzr
  rw [hqc, dist_zero_right, dist_eq_norm, one_div] at hsch
  have hqz_le : ‖q z‖ ≤ ‖z - c‖ / r' := by
    have h1 : ‖q z‖ ≤ ‖z - c‖ / r := by
      simpa only [div_eq_mul_inv, mul_comm] using hsch
    exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg _) hr' hr'r.le)
  have hqz_lt : ‖q z‖ < 1 := hq_norm z hzr
  have hsp := disk_schwarz_pick_bound hr' hr'r hq hq_norm hzr'
  have h1p_ne : ∀ w ∈ ball c r, 1 + q w ≠ 0 := by
    intro w hw h0
    have heq : q w = -1 := by
      calc q w = (1 + q w) - 1 := by ring
        _ = 0 - 1 := by rw [h0]
        _ = -1 := by ring
    have hn := congrArg norm heq
    rw [norm_neg, norm_one] at hn
    linarith [hq_norm w hw]
  have hP_eq : ∀ w ∈ ball c r, P w = ((2*A:ℝ):ℂ) * q w / (1 + q w) := by
    intro w hw
    apply (eq_div_iff (h1p_ne w hw)).mpr
    dsimp only [q]
    rw [← div_self (hden w hw), ← add_div, sub_add_cancel]
    ring
  have hP_ev : P =ᶠ[𝓝 z] (fun w => ((2*A:ℝ):ℂ) * q w / (1 + q w)) := by
    filter_upwards [isOpen_ball.mem_nhds hzr] with w hw using hP_eq w hw
  have hqd_at : DifferentiableAt ℂ q z := hq.differentiableAt (isOpen_ball.mem_nhds hzr)
  have hderivP : deriv P z = ((2*A:ℝ):ℂ) * deriv q z / (1 + q z)^2 := by
    rw [hP_ev.deriv_eq]
    have hd := ((hqd_at.hasDerivAt.const_mul (((2*A:ℝ):ℂ))).div
      ((hasDerivAt_const z (1:ℂ)).add hqd_at.hasDerivAt) (h1p_ne z hzr))
    have he : deriv (fun w => ((2*A:ℝ):ℂ) * q w / (1 + q w)) z = _ := hd.deriv
    rw [he]
    simp only [Pi.add_apply, zero_add]
    field_simp [h1p_ne z hzr] <;> ring
  have h1_sub : 1 - ‖q z‖ ≤ ‖1 + q z‖ := by
    have ht := norm_add_le (1 + q z) (-q z)
    have hcan : (1 + q z) + (-q z) = 1 := by ring
    rw [hcan, norm_one, norm_neg] at ht
    linarith
  have h1_pos : 0 < 1 - ‖q z‖ := by linarith
  have hnorm_P : ‖deriv P z‖ ≤ 2 * A * ‖deriv q z‖ / (1 - ‖q z‖)^2 := by
    rw [hderivP, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos h1_pos 2)
      (pow_le_pow_left₀ h1_pos.le h1_sub 2)
  have h1q2_pos : 0 < 1 - ‖q z‖^2 := by nlinarith [norm_nonneg (q z)]
  have hsp' : ‖deriv q z‖ ≤ (r' / (r'^2 - ‖z - c‖^2)) * (1 - ‖q z‖^2) :=
    (div_le_iff₀ h1q2_pos).mp hsp
  have hrat_q : (1 + ‖q z‖) / (1 - ‖q z‖) ≤ (r' + ‖z - c‖) / (r' - ‖z - c‖) := by
    apply (div_le_div_iff₀ h1_pos (by linarith : 0 < r' - ‖z - c‖)).mpr
    have hm := (le_div_iff₀ hr').mp hqz_le
    nlinarith
  have hstep1 : 2 * A * ‖deriv q z‖ / (1 - ‖q z‖)^2 ≤
      2 * A * (r' / (r'^2 - ‖z - c‖^2)) * ((1 + ‖q z‖) / (1 - ‖q z‖)) := by
    calc
      2 * A * ‖deriv q z‖ / (1 - ‖q z‖)^2 ≤
          2 * A * ((r' / (r'^2 - ‖z - c‖^2)) * (1 - ‖q z‖^2)) / (1 - ‖q z‖)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsp' (by positivity))
          (sq_nonneg _)
      _ = 2 * A * (r' / (r'^2 - ‖z - c‖^2)) * ((1 + ‖q z‖) / (1 - ‖q z‖)) := by
        generalize r' / (r'^2 - ‖z - c‖^2) = D
        field_simp [h1_pos.ne'] <;> ring
  have hr2_pos : 0 < r'^2 - ‖z - c‖^2 := by nlinarith [norm_nonneg (z - c)]
  have hstep2 : 2 * A * (r' / (r'^2 - ‖z - c‖^2)) * ((1 + ‖q z‖) / (1 - ‖q z‖)) ≤
      (2 * r' / (r' - ‖z - c‖)^2) * A := by
    calc
      _ ≤ 2 * A * (r' / (r'^2 - ‖z - c‖^2)) * ((r' + ‖z - c‖) / (r' - ‖z - c‖)) :=
        mul_le_mul_of_nonneg_left hrat_q (by positivity)
      _ = (2 * r' / (r' - ‖z - c‖)^2) * A := by
        have hsum_ne : r' + ‖z - c‖ ≠ 0 := by positivity
        have hdiff_ne : r' - ‖z - c‖ ≠ 0 := by linarith
        have hfac : r'^2 - ‖z - c‖^2 = (r' - ‖z - c‖) * (r' + ‖z - c‖) := by ring
        rw [hfac]
        field_simp [hsum_ne, hdiff_ne] <;> ring
  have hstep3 : (2 * r' / (r' - ‖z - c‖)^2) * A ≤ (2 * r' / (r' - r₀)^2) * A := by
    apply mul_le_mul_of_nonneg_right _ hA.le
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) 2)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact hnorm_P.trans (hstep1.trans (hstep2.trans hstep3))

/-- Theorem 1.4(1): Extremal concentric Borel--Caratheodory derivative bound on open disks. -/
theorem disk_realPart_deriv_bound_sharp {P : ℂ → ℂ} {c z : ℂ} {r₀ r B : ℝ}
    (hB : 0 < B) (hr₀_nonneg : 0 ≤ r₀) (hr₀ : r₀ < r)
    (hP : DifferentiableOn ℂ P (ball c r)) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c r, (P w).re ≤ B)
    (hz : z ∈ closedBall c r₀) :
    ‖deriv P z‖ ≤ (2 * r / (r - r₀)^2) * B := by
  have hsub : ∀ r' ∈ Ioo r₀ r, ‖deriv P z‖ ≤ (2 * r' / (r' - r₀)^2) * B := by
    intro r' hr'
    let C : ℝ := 2 * r' / (r' - r₀)^2
    have hC_pos : 0 < C := by
      dsimp [C]
      have : 0 < r' := lt_of_le_of_lt hr₀_nonneg hr'.1
      have : 0 < r' - r₀ := sub_pos.mpr hr'.1
      positivity
    by_contra hlt
    push_neg at hlt
    let ε : ℝ := (‖deriv P z‖ - C * B) / (2 * C)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hb := disk_realPart_deriv_strict_subradius (A := B + ε)
      (by positivity) hr₀_nonneg hr'.1 hr'.2 hP hPc
      (fun w hw => lt_of_le_of_lt (hRe w hw) (by linarith)) hz
    change ‖deriv P z‖ ≤ C * (B + ε) at hb
    have hCε : C * ε = (‖deriv P z‖ - C * B) / 2 := by
      dsimp only [ε]
      field_simp [hC_pos.ne'] <;> ring
    linarith
  have hne : (r - r₀)^2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hr₀).ne'
  have hc : ContinuousAt (fun x : ℝ => (2 * x / (x - r₀)^2) * B) r :=
    (((continuousAt_const.mul continuousAt_id).div
      ((continuousAt_id.sub continuousAt_const).pow 2) hne).mul continuousAt_const)
  exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT hr₀] with r' hr' using hsub r' hr')

/-- Direct corollary in the exact form of Theorem 1.4(1) for nonvanishing analytic functions. -/
theorem analytic_logDerivative_bound_sharp {f : ℂ → ℂ} {c z : ℂ} {r₀ B₀ : ℝ} {R : ℝ≥0}
    (hR : 0 < R) (hB₀ : 0 < B₀) (hr₀_nonneg : 0 ≤ r₀) (hr₀ : r₀ < (R:ℝ))
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ w ∈ closedBall c R, f w ≠ 0)
    (hlog : ∀ w ∈ ball c (R:ℝ), Real.log (‖f w‖ / ‖f c‖) ≤ B₀)
    (hz : z ∈ closedBall c r₀) :
    ‖deriv f z / f z‖ ≤ (2 * (R:ℝ) / ((R:ℝ) - r₀)^2) * B₀ := by
  obtain ⟨P, hPc, hP, hPd, he⟩ := exists_normalized_disk_log hR hf hn
  have hRe : ∀ w ∈ ball c (R:ℝ), (P w).re ≤ B₀ := by
    intro w hw
    rw [normalized_disk_log_re (he w hw)]
    exact hlog w hw
  have hb := disk_realPart_deriv_bound_sharp hB₀ hr₀_nonneg hr₀ hP hPc hRe hz
  have hzin : z ∈ ball c (R:ℝ) := closedBall_subset_ball hr₀ hz
  rwa [(hPd z hzin).deriv] at hb

/-- Sharpened unit-disk bound on H'/H: replaces Pass 117's coefficient 288 by 40. -/
theorem zetaReflectedFunction_logDerivative_bound_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      40 * Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := Real.log (2*(1+3*(|t|+3)*(|t|+4)))
  have hB : 0 < B := zetaLocalLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re ≤ B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) := closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by norm_num : (0:ℝ) < 1/2)
      (zetaReflectedFunction_center_lower t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    simpa only [show (1+3*(|t|+3)*(|t|+4))/(1/2:ℝ) = 2*(1+3*(|t|+3)*(|t|+4)) by ring] using h
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (1:ℝ) < 5/4)
    hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hb
  exact hb.trans_eq (by ring)

/-- Sharpened radius-9/8 bound on H'/H: replaces Pass 119's coefficient 1216 by 160. -/
theorem zetaReflectedFunction_logDerivative_bound_extended_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/8)) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      160 * Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := Real.log (2*(1+3*(|t|+3)*(|t|+4)))
  have hB : 0 < B := zetaLocalLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re ≤ B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) := closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by norm_num : (0:ℝ) < 1/2)
      (zetaReflectedFunction_center_lower t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    simpa only [show (1+3*(|t|+3)*(|t|+4))/(1/2:ℝ) = 2*(1+3*(|t|+3)*(|t|+4)) by ring] using h
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (9/8:ℝ) < 5/4)
    hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hb
  exact hb.trans_eq (by ring)

end
end JacobsthalFormal
