import TwinJacobsthal.Pass136HighLayers

namespace TwinJacobsthal.Pass143
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Set MeasureTheory
open Pass103 Pass104 Pass107 Pass136
noncomputable section
set_option maxHeartbeats 2500000

private theorem exp6000_le {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) :
    Real.exp 6000 ≤ (q:ℝ) :=
  (Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)

theorem arithmetic_residual_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {x : ℝ} (hx : 0≤x) :
    |x*arithmetic q x-(∫ u in (0:ℝ)..x,arithmetic q u)-2*(∫ u in (x-1)..x,arithmetic q u)|≤12/1000000 := by
  have hr : 1<(q:ℝ) := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hL : 600000≤Real.log (q:ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have e := arithmetic_renewal hr hx
  dsimp only at e
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤6905/1000) (by norm_num : (0:ℝ)<600000) hL
  have lo := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤53/10) (by norm_num : (0:ℝ)<600000) hL
  rw [neg_div] at e
  exact abs_le.mpr ⟨by linarith only [e.1,lo],by linarith only [e.2,hi]⟩

theorem err_seed0_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : err q x ≤ 70/10^6 := by
  let W := (q:ℝ)^x
  have hq₆ := exp6000_le hq
  have hq₁ : (1:ℝ) < q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hq₀ : (0:ℝ) < q := by linarith
  have hq19 : 19 ≤ q := by exact_mod_cast (show (19:ℝ) ≤ q by linarith [Real.add_one_le_exp (6000:ℝ)])
  have hW1 : 1 ≤ W := Real.one_le_rpow hq₁.le hx.1
  have hWq : W ≤ (q:ℝ) := by
    simpa only [W,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq₁.le hx.2
  have h0 := directional_zeroth_high hq hx.1 hW1 (Real.log_rpow hq₀ _)
  have hS := signed_base_cutoff hq19 (by linarith : 0 ≤ W) hWq
  have hG := arithmetic_signed_gap hq₆ (show x ≤ 5 by linarith [hx.2])
  have hx₂ : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 2
  have hL : 6000 ≤ Real.log (q:ℝ) := (Real.le_log_iff_exp_le hq₀).mpr hq₆
  have hL₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6000) hL 2)
    (sieveV_pos q).le
  have hV : sieveV q ≤ 1/10^6 := by linarith only [(v_upper_6000 hq₆).1,hL₂]
  have hm : model coefficient x=coefficient*x^2 := by rw [model,state_initial _ _ hx.2]
  change |arithmetic q x-model coefficient x| ≤ _
  rw [hm]
  exact abs_le.mpr ⟨by nlinarith only [h0.1,hS.1,hG.1,hx₂,hV],
    by nlinarith only [h0.2,hS.2,hG.2,hx₂]⟩

theorem err_seed1_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {x : ℝ}
    (hx : x ∈ Icc (1:ℝ) 2) : err q x ≤ 300/10^6 := by
  let L := Real.log q
  let W := (q:ℝ)^x
  let P := primeJWindow q W
  let f := fun p : ℝ => coefficient*((Real.log W-Real.log p)/L)^2
  let g := fun p : ℝ => sieveV q*J0Inclusive (W/p)
  have hq₆ := exp6000_le hq
  have hq₁ : (1:ℝ) < q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hq₀ : (0:ℝ) < q := by linarith
  have hq5 : 5 ≤ q := by exact_mod_cast (show (5:ℝ) ≤ q by linarith [Real.add_one_le_exp (6000:ℝ)])
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hL : 0 < L := Real.log_pos hq₁
  have hW1 : 1 ≤ W := Real.one_le_rpow hq₁.le (by linarith [hx.1])
  have hW2 : W ≤ (q:ℝ)^2 := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hq₁.le (show x≤(2:ℕ) from hx.2)
  have hlog : Real.log W=x*L := Real.log_rpow hq₀ _
  have h0 := directional_zeroth_high hq (show 0≤x by linarith [hx.1]) hW1 hlog
  have hx₂ : x^2 ≤ 4 := (pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2).trans_eq (by norm_num)
  have hxlag : (x-1)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (show x-1 ≤ 1 by linarith [hx.2]) 2
  have hp (p : ℕ) (hp : p ∈ P) : -(19/10^6:ℝ) ≤ g p-f p ∧ g p-f p ≤ 68/10^6 := by
    obtain ⟨_,hpq,hpW⟩ := (mem_primeJWindow (by linarith : 0 ≤ W)).mp hp
    have hp₀ : 0 < (p:ℝ) := hq₀.trans_le hpq
    let y := (Real.log W-Real.log p)/L
    have hy₀ : 0 ≤ y := div_nonneg (sub_nonneg.mpr (Real.log_le_log hp₀ hpW)) hL.le
    have hy₁ : y ≤ 1 := by
      apply (div_le_iff₀ hL).mpr
      rw [hlog,one_mul]
      linarith only [Real.log_le_log hq₀ hpq, mul_le_mul_of_nonneg_right hx.2 hL.le]
    have hy₂ : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ hy₀ hy₁ 2
    have hlog' : Real.log (W/p)=y*L := by
      rw [Real.log_div (by linarith : W≠0) hp₀.ne']
      exact (div_mul_cancel₀ _ hL.ne').symm
    have he := directional_zeroth_high hq hy₀ ((one_le_div hp₀).mpr hpW) hlog'
    change -(19/10^6:ℝ) ≤ sieveV q*J0Inclusive (W/p)-coefficient*y^2 ∧
      sieveV q*J0Inclusive (W/p)-coefficient*y^2 ≤ 68/10^6
    exact ⟨by linarith only [he.1,hy₂],by linarith only [he.2,hy₂]⟩
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ jWeight p :=
    jWeight_nonneg (by exact_mod_cast hq3.trans ((mem_primeJWindow (by linarith : 0 ≤ W)).mp hp).2.1)
  have hsum : -(19/10^6:ℝ)*firstMass P jWeight ≤ weightedJWindow q W g-weightedJWindow q W f ∧
      weightedJWindow q W g-weightedJWindow q W f ≤ (68/10^6:ℝ)*firstMass P jWeight := by
    unfold weightedJWindow firstMass
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro p hP
      rw [← mul_sub,mul_comm (-(19/10^6:ℝ))]
      exact mul_le_mul_of_nonneg_left (hp p hP).1 (hw p hP)
    · apply Finset.sum_le_sum
      intro p hP
      rw [← mul_sub,mul_comm (68/10^6:ℝ)]
      exact mul_le_mul_of_nonneg_left (hp p hP).2 (hw p hP)
  have hm := first_mass_le hq₆ hx.1 hx.2
  change firstMass P jWeight ≤ 7/5 at hm
  have h₁ := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 19/10^6)
  have h₂ := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 68/10^6)
  let V := weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)
  have hmoment := abs_le.mp (first_moment_error_high hq hx.1)
  change -(6/1000000*((x-1)*L)^2) ≤ V-L^2*momentShape x ∧
    V-L^2*momentShape x ≤ (6/1000000)*((x-1)*L)^2 at hmoment
  have hmv : -(6/10^6)*(x-1)^2 ≤ V/L^2-momentShape x ∧
      V/L^2-momentShape x ≤ (6/10^6)*(x-1)^2 := by
    have hrewrite : V/L^2-momentShape x = (V-L^2*momentShape x)/L^2 := by field_simp [hL.ne']
    rw [hrewrite]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
      nlinarith only [hmoment.1]
    · apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
      nlinarith only [hmoment.2]
  have hc : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hc' : coefficient ≤ 1 := by unfold coefficient; linarith only [initial_coefficient.2]
  have hneg := mul_le_mul_of_nonneg_left hmv.1 hc
  have hpos := mul_le_mul_of_nonneg_left hmv.2 hc
  have hcap := mul_le_mul hc' hxlag (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hf : weightedJWindow q W f = coefficient*(V/L^2) := by
    unfold f V weightedJWindow
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hs := signed_first_layer hq5 (by linarith : 0 ≤ W) hW2
  have hg := arithmetic_signed_gap hq₆ (show x≤5 by linarith [hx.2])
  change |arithmetic q x-model coefficient x|≤_
  rw [model_first_interval coefficient hx.1 hx.2]
  exact abs_le.mpr ⟨by nlinarith only [h0.1,hs,hsum.2,h₂,hx₂,hg.1,hf,hpos,hcap],
    by nlinarith only [h0.2,hs,hsum.1,h₁,hx₂,hg.2,hf,hneg,hcap]⟩

theorem err_renewal_high {q : ℕ} (hq : Real.exp 600000+1≤(q:ℝ)) {x : ℝ} (hx : x∈Icc (2:ℝ) 5) :
    x*err q x≤12/1000000+(∫ u in (0:ℝ)..x,err q u)+2*(∫ u in (x-1)..x,err q u) := by
  let J := arithmetic q
  let j := model coefficient
  let d := fun u => J u-j u
  have hq1 : (1:ℝ)≤q := by linarith [exp6000_le hq, Real.add_one_le_exp (6000:ℝ)]
  have hx0 : 0≤x := by linarith [hx.1]
  have integral (a b : ℝ) : (∫ u in a..b,d u)=(∫ u in a..b,J u)-(∫ u in a..b,j u) :=
    intervalIntegral.integral_sub (arithmetic_mono hq1).intervalIntegrable ((model_cont coefficient).intervalIntegrable ..)
  have H := abs_le.mp (arithmetic_residual_high hq hx0)
  have hm := model_renewal coefficient (by linarith [hx.1] : 1≤x) hx.2
  have A := abs_le.mp (intervalIntegral.abs_integral_le_integral_abs (f:=d) (μ:=volume) hx0)
  have B := abs_le.mp (intervalIntegral.abs_integral_le_integral_abs (f:=d) (μ:=volume) (by linarith : x-1≤x))
  change -(∫ u in (0:ℝ)..x,err q u)≤_ ∧ _≤(∫ u in (0:ℝ)..x,err q u) at A
  change -(∫ u in (x-1)..x,err q u)≤_ ∧ _≤(∫ u in (x-1)..x,err q u) at B
  rw [integral] at A B
  change x*j x=(∫ u in (0:ℝ)..x,j u)+2*(∫ u in (x-1)..x,j u) at hm
  change _ ≤ x*J x-(∫ u in (0:ℝ)..x,J u)-2*(∫ u in (x-1)..x,J u) ∧ _ ≤ _ at H
  change x*|J x-j x|≤_
  rcases le_total (J x) (j x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [A.1,B.1,H.1,hm]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [A.2,B.2,H.2,hm]

end
end TwinJacobsthal.Pass143
