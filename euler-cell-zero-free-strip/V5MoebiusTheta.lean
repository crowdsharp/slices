import V5MoebiusDecay
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer.EnvelopeTransfer
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
noncomputable section
/-- Sharpened unsmoothed von Mangoldt error bound for x >= 2e. -/
theorem mangoldtSummatory_explicit_decay_sharp {x : ℝ} (hx : 2 * Real.exp 4 ≤ x) :
    |mangoldtSummatory x / x - 1| ≤ mangoldtExplicitErrorSharp x := by
  have he1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hx0 : 0 < x := by linarith
  have henv_pos : 0 < mangoldtLocalEnvelopeSharp x := by
    have hl : 0 < Real.log (2*x) := Real.log_pos (by linarith)
    have := smoothedMangoldtDecayCoefficientSharp_pos
    unfold mangoldtLocalEnvelopeSharp
    positivity
  let θ : ℝ := Real.sqrt (mangoldtLocalEnvelopeSharp x) /
    (1 + 2 * Real.sqrt (mangoldtLocalEnvelopeSharp x))
  have hθ_pos : 0 < θ := by dsimp [θ]; have := Real.sqrt_pos.mpr henv_pos; positivity
  have hθ_half : θ < 1/2 := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.sqrt_nonneg (mangoldtLocalEnvelopeSharp x)]
  have h : 0 < θ * x := mul_pos hθ_pos hx0
  have hxh : Real.exp 4 ≤ x - θ * x := by
    have := mul_le_mul_of_nonneg_right hθ_half.le hx0.le
    nlinarith
  have hsec := mangoldtSummatory_secant_bounds h (by nlinarith : θ * x < x)
  have hb_int : ∀ y : ℝ, Real.exp 4 ≤ y → y ∈ Icc (x/2) (2*x) →
      |integratedMangoldtSum y - y^2/2| ≤ y^2 * mangoldtLocalEnvelopeSharp x := by
    intro y hye hy_int
    have hy0 : 0 < y := (Real.exp_pos 4).trans_le hye
    have hid : integratedMangoldtSum y - y^2/2 = y^2 * (smoothedMangoldtSum y / y - 1/2) := by
      rw [integratedMangoldtSum_eq_mul_smoothed hy0]; field_simp<;> ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg y)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
    refine (smoothedMangoldtSum_decay_bound_sharp hye).trans ?_
    have hl0 := Real.log_le_log (by linarith : 0 < x/2) hy_int.1
    have hl1 := Real.log_le_log hy0 hy_int.2
    have hyn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hsq : (Real.log y)^2 ≤ (Real.log (2*x))^2 := by nlinarith
    have hC : 0 < 4000 * zetaContourLinearConstantSharp := by
      have := zetaContourLinearConstantSharp_ge_one; positivity
    have hexp : Real.exp (-Real.sqrt (Real.log y) / (4000 * zetaContourLinearConstantSharp)) ≤
        Real.exp (-Real.sqrt (Real.log (x/2)) / (4000 * zetaContourLinearConstantSharp)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Real.sqrt_le_sqrt hl0)) hC.le)
    unfold smoothedMangoldtDecayBoundSharp mangoldtLocalEnvelopeSharp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq smoothedMangoldtDecayCoefficientSharp_pos.le)
      hexp (Real.exp_pos _).le (mul_nonneg smoothedMangoldtDecayCoefficientSharp_pos.le (sq_nonneg _))
  have he0 := abs_le.mp (hb_int x (by linarith) ⟨by linarith, by linarith⟩)
  have heL := abs_le.mp (hb_int (x - θ*x) hxh ⟨by nlinarith, by nlinarith⟩)
  have heU := abs_le.mp (hb_int (x + θ*x) (by linarith) ⟨by nlinarith, by nlinarith⟩)
  have hsL := (div_le_iff₀ h).mp hsec.1
  have hsU := (le_div_iff₀ h).mp hsec.2
  let U : ℝ := mangoldtLocalEnvelopeSharp x
  have hθ2 : θ^2 ≤ 1/4 := by nlinarith
  have hcoef_L : x^2 * U + (x - θ*x)^2 * U ≤ (9/4) * x^2 * U := by
    have hcoef : 1+(1-θ)^2 ≤ (9/4:ℝ) := by nlinarith only [hθ2, hθ_pos]
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg x) henv_pos.le)
    nlinarith only [hm]
  have hcoef_U : (x + θ*x)^2 * U + x^2 * U ≤ (9/2) * x^2 * U := by
    have hcoef : (1+θ)^2+1 ≤ (9/2:ℝ) := by nlinarith only [hθ2, hθ_half]
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg x) henv_pos.le)
    nlinarith only [hm]
  have habs_psi : |mangoldtSummatory x - x| ≤ (θ*x)/2 + ((9/2)*x^2*U)/(θ*x) := by
    apply abs_le.mpr
    constructor
    · have hd : (θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U ≤ (θ*x)*mangoldtSummatory x := by
        nlinarith [hsL, he0.1, heL.2, hcoef_L, mul_nonneg (sq_nonneg x) henv_pos.le]
      have hdiv : ((θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U)/(θ*x) ≤ mangoldtSummatory x :=
        (div_le_iff₀ h).mpr (by rw [mul_comm (mangoldtSummatory x)]; exact hd)
      have heq : ((θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U)/(θ*x) =
          x - (θ*x)/2 - ((9/2)*x^2*U)/(θ*x) := by field_simp [h.ne']<;> ring
      rw [heq] at hdiv
      linarith only [hdiv]
    · have hu_b : (θ*x)*mangoldtSummatory x ≤ (θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U := by
        nlinarith [hsU, heU.2, he0.1, hcoef_U, mul_nonneg (sq_nonneg x) henv_pos.le]
      have hdiv : mangoldtSummatory x ≤ ((θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U)/(θ*x) :=
        (le_div_iff₀ h).mpr (by rw [mul_comm (mangoldtSummatory x)]; exact hu_b)
      have heq : ((θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U)/(θ*x) =
          x + (θ*x)/2 + ((9/2)*x^2*U)/(θ*x) := by field_simp [h.ne']<;> ring
      rw [heq] at hdiv
      linarith only [hdiv]
  have hrel : |mangoldtSummatory x / x - 1| ≤ θ/2 + (9/2)*U/θ := by
    rw [show mangoldtSummatory x / x - 1 = (mangoldtSummatory x - x) / x by field_simp [hx0.ne']<;> ring,
      abs_div, abs_of_pos hx0]
    exact (div_le_div_of_nonneg_right habs_psi hx0.le).trans_eq (by field_simp [hx0.ne', hθ_pos.ne']<;> ring)
  have hdiv_θ : U / θ = Real.sqrt U + 2 * U := by
    dsimp [θ]
    have hs := Real.sq_sqrt henv_pos.le
    have hsp := Real.sqrt_pos.mpr henv_pos
    field_simp [hsp.ne']
    nlinarith only [hs]
  have hθ_le : θ ≤ Real.sqrt U := by
    dsimp [θ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (Real.sqrt U)]
  rw [mul_div_assoc, hdiv_θ] at hrel
  unfold mangoldtExplicitErrorSharp
  dsimp [U] at hrel hθ_le
  linarith

/-- Sharpened inverse-cubic Chebyshev theta decay with C_sharp (~9.963e120). -/
theorem primeThetaSummatory_log_cube_decay_sharp {x : ℝ} (hx4 : 2 * Real.exp 4 ≤ x) :
    |primeThetaSummatory x / x - 1| ≤ primeThetaLogDecayConstantSharp / (Real.log (x/2))^3 := by
  have hx : 2*Real.exp 1 ≤ x := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤4)) (by norm_num : (0:ℝ)≤2)).trans hx4
  have hx2 : Real.exp 1 ≤ x/2 := by linarith
  have hx2p := (Real.exp_pos 1).trans_le hx2
  have hl : 1 ≤ Real.log (x/2) := by simpa using Real.log_le_log (Real.exp_pos 1) hx2
  have hl0 : 0 < Real.log (x/2) := by linarith
  let k : ℝ := 4000 * zetaContourLinearConstantSharp
  have hk : 0 < k := by dsimp [k]; have := zetaContourLinearConstantSharp_ge_one; positivity
  have hpow : (Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k) ≤
      (Nat.factorial 16 : ℝ) * k^16 := by
    let u := Real.sqrt (Real.log (x/2))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hf : (0:ℝ) < Nat.factorial 16 := by exact_mod_cast Nat.factorial_pos 16
    have hp := Real.pow_div_factorial_le_exp (u / k) (div_nonneg hu hk.le) 16
    have h1 : u^16 ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) := by
      have h2 := (div_le_iff₀ hf).mp hp
      rw [div_pow] at h2
      have h3 := (div_le_iff₀ (pow_pos hk 16)).mp h2
      nlinarith only [h3]
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u / k)).le
    have hexp1 : Real.exp (u / k) * Real.exp (-u / k) = 1 := by
      rw [← Real.exp_add, show u/k + -u/k = 0 by ring, Real.exp_zero]
    have hu16 : u^16 = (Real.log (x/2))^8 := by
      dsimp [u]; rw [show 16 = 2 * 8 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    calc
      (Real.log (x/2))^8 * Real.exp (-u / k) = u^16 * Real.exp (-u / k) := by rw [hu16]
      _ ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) * Real.exp (-u / k) := h4
      _ = (Nat.factorial 16 : ℝ) * k^16 := by rw [mul_assoc, hexp1, mul_one]
  have hlog2x : (Real.log (2*x))^2 ≤ (1 + Real.log 4)^2 * (Real.log (x/2))^2 := by
    have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
    have he : Real.log (2*x) = Real.log 4 + Real.log (x/2) := by
      rw [show 2*x = 4*(x/2) by ring, Real.log_mul (by norm_num) hx2p.ne']
    have hb : Real.log (2*x) ≤ (1 + Real.log 4) * Real.log (x/2) := by
      rw [he]; nlinarith [mul_le_mul_of_nonneg_left hl h4]
    have hn : 0 ≤ Real.log (2*x) := by rw [he]; linarith
    nlinarith [mul_self_le_mul_self hn hb]
  have henv6 : mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤ mangoldtLogDecayConstantSharp := by
    calc
      mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤
          smoothedMangoldtDecayCoefficientSharp * ((1 + Real.log 4)^2 * (Real.log (x/2))^2) *
            Real.exp (-Real.sqrt (Real.log (x/2)) / k) * (Real.log (x/2))^6 := by
        unfold mangoldtLocalEnvelopeSharp
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog2x smoothedMangoldtDecayCoefficientSharp_pos.le)
            (Real.exp_pos _).le) (pow_nonneg hl0.le 6)
      _ = ((1 + Real.log 4)^2 * smoothedMangoldtDecayCoefficientSharp) *
          ((Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k)) := by ring
      _ ≤ mangoldtLogDecayConstantSharp := by
        have hm := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (sq_nonneg (1 + Real.log 4)) smoothedMangoldtDecayCoefficientSharp_pos.le)
        simpa only [mangoldtLogDecayConstantSharp, k, mul_assoc] using hm
  have hu_nonneg : 0 ≤ mangoldtLocalEnvelopeSharp x := by
    unfold mangoldtLocalEnvelopeSharp
    have := smoothedMangoldtDecayCoefficientSharp_pos
    positivity
  have hsqrt_b : Real.sqrt (mangoldtLocalEnvelopeSharp x) * (Real.log (x/2))^3 ≤
      Real.sqrt mangoldtLogDecayConstantSharp := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 := by
        rw [mul_pow, Real.sq_sqrt hu_nonneg]<;> ring
      _ ≤ _ := henv6
  have hL36 : (Real.log (x/2))^3 ≤ (Real.log (x/2))^6 := by
    have hL3 : 1 ≤ (Real.log (x/2))^3 := one_le_pow₀ hl
    nlinarith [sq_nonneg ((Real.log (x/2))^3 - 1)]
  have hu3 := (mul_le_mul_of_nonneg_left hL36 hu_nonneg).trans henv6
  have hpsi_cube : mangoldtExplicitErrorSharp x ≤
      (5 * Real.sqrt mangoldtLogDecayConstantSharp + 9 * mangoldtLogDecayConstantSharp) /
        (Real.log (x/2))^3 := by
    apply (le_div_iff₀ (pow_pos hl0 3)).mpr
    unfold mangoldtExplicitErrorSharp
    nlinarith only [hsqrt_b, hu3]
  have hx1 : 1 ≤ x := by have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1); linarith
  have hx0 : 0 < x := by linarith
  have hgap : |primeThetaSummatory x / x - 1| ≤
      |mangoldtSummatory x / x - 1| + (Real.sqrt x / 3 + 3) * Real.log x / x := by
    rw [show primeThetaSummatory x / x - 1 =
      (mangoldtSummatory x / x - 1) - (mangoldtSummatory x - primeThetaSummatory x) / x by ring]
    calc
      _ ≤ |mangoldtSummatory x / x - 1| + |(mangoldtSummatory x - primeThetaSummatory x) / x| :=
        abs_sub _ _
      _ = |mangoldtSummatory x / x - 1| + (mangoldtSummatory x - primeThetaSummatory x) / x := by
        rw [abs_of_nonneg (div_nonneg (mangoldt_primeTheta_gap_nonneg x) hx0.le)]
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (mangoldt_primeTheta_gap_bound hx1) hx0.le)
  refine hgap.trans ((add_le_add ((mangoldtSummatory_explicit_decay_sharp hx4).trans hpsi_cube)
    (primePowerCorrection_log_cube_bound hx)).trans_eq ?_)
  unfold primeThetaLogDecayConstantSharp
  ring


end
end JacobsthalFormal.V5Transfer.EnvelopeTransfer
