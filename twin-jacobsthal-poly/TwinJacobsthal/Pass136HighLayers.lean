import TwinJacobsthal.Pass136HighMoment
import TwinJacobsthal.Pass135OneSided
import TwinJacobsthal.Pass105PairLayer

namespace TwinJacobsthal.Pass136
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Pass103 Pass104 Pass105 Pass107
noncomputable section
set_option maxHeartbeats 4000000

theorem directional_zeroth_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {Y W : ℝ}
    (hY : 0 ≤ Y) (hW : 1 ≤ W) (hlog : Real.log W = Y*Real.log q) :
    coefficient*Y^2-(18*Y^2+1)/10^6 ≤ sieveV q*J0Inclusive W ∧
    sieveV q*J0Inclusive W ≤ coefficient*Y^2+(65*Y^2+3)/10^6 := by
  let L := Real.log q
  let V := sieveV q
  have hqL : Real.exp 600000 ≤ (q:ℝ) := by linarith
  have hq0 : 0 < (q:ℝ) := (Real.exp_pos _).trans_le hqL
  have hq6 : Real.exp 6000 ≤ (q:ℝ) := (Real.exp_le_exp.mpr (by norm_num)).trans hqL
  have hL : 600000 ≤ L := (Real.le_log_iff_exp_le hq0).mpr hqL
  have hV : 0 ≤ V := (sieveV_pos q).le
  have hl : (2497247/1000000:ℝ) ≤ V*L^2 := by
    have h := (v_large_lower (by norm_num : (6000:ℝ)≤600000) hqL).2
    exact (by norm_num : (2497247/1000000:ℝ) ≤ _).trans h
  have hu : V*L^2 ≤ 24981/10000 := (v_upper_6000 hq6).1
  have hVl : V*L ≤ (24981/10000)/600000 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hL (mul_nonneg hV (by linarith : 0 ≤ L))]
  have hV0 : V ≤ (24981/10000)/600000^2 := by
    linarith only [hVl,mul_le_mul_of_nonneg_left hL hV]
  have hp := polynomial_J0 hW
  rw [hlog] at hp
  change (6311/100000)*(Y*L)^2-340 ≤ J0Inclusive W ∧
      J0Inclusive W ≤ (6312/100000)*(Y*L)^2+(65/100)*(Y*L)+341 at hp
  have hb₁ := mul_le_mul_of_nonneg_left hp.1 hV
  have hb₂ := mul_le_mul_of_nonneg_left hp.2 hV
  have hc₁ : (157618/10^6:ℝ) ≤ coefficient := by unfold coefficient; linarith only [initial_coefficient.1]
  have hc₂ : coefficient ≤ 157619/10^6 := by unfold coefficient; linarith only [initial_coefficient.2]
  have h₁ := mul_le_mul_of_nonneg_right hl (sq_nonneg Y)
  have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg Y)
  have h₃ := mul_le_mul_of_nonneg_right hVl hY
  have h₄ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg Y)
  have h₅ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg Y)
  constructor
  · change _ ≤ V*J0Inclusive W
    nlinarith only [hb₁,h₁,h₅,hV0,sq_nonneg Y]
  · change V*J0Inclusive W ≤ _
    nlinarith only [hb₂,h₂,h₃,h₄,hV0,sq_nonneg Y,sq_nonneg (Y-1),hY]

/-- First two signed layers with a separate positive pair term. -/
def firstLayerFloor (X : ℝ) : ℝ :=
  coefficient*(X^2-momentShape X)-(65/10^6)*momentShape X-(18*X^2+7+(X-1)^2)/10^6

theorem arithmetic_pair_floor_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ))
    {X : ℝ} (hx : 1 ≤ X) (ht : X ≤ 51/20) :
    firstLayerFloor X+pairLayer q ((q:ℝ)^X) ≤ arithmetic q X := by
  let L := Real.log q
  let W := (q:ℝ)^X
  let f := fun p : ℝ => (coefficient+65/10^6)*((Real.log W-Real.log p)/L)^2
  let g := fun p : ℝ => sieveV q*J0Inclusive (W/p)
  let P := primeJWindow q W
  have hq6 : Real.exp 6000 ≤ (q:ℝ) := by
    have h := Real.exp_le_exp.mpr (show (6000:ℝ)≤600000 by norm_num)
    linarith
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hq5 : 5 ≤ q := by exact_mod_cast (show (5:ℝ) ≤ q by linarith [Real.add_one_le_exp (6000:ℝ)])
  have hL : 0 < L := Real.log_pos hq1
  have hW1 : 1 ≤ W := Real.one_le_rpow hq1.le (by linarith)
  have hW3 : W ≤ (q:ℝ)^3 := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hq1.le (show X≤(3:ℕ) by norm_num; linarith)
  have hlog : Real.log W = X*L := Real.log_rpow (by linarith) _
  have h₀ := (directional_zeroth_high hq (by linarith : 0 ≤ X) hW1 hlog).1
  have hg : ∀ p ∈ P, g p ≤ f p+3/10^6 := by
    intro p hp
    obtain ⟨_,hpq,hpW⟩ := (mem_primeJWindow (by linarith : 0 ≤ W)).mp hp
    have hp0 : 0 < (p:ℝ) := by linarith
    let Y := (Real.log W-Real.log p)/L
    have hY : 0 ≤ Y := div_nonneg (sub_nonneg.mpr (Real.log_le_log hp0 hpW)) hL.le
    have hW' : 1 ≤ W/p := (one_le_div hp0).mpr hpW
    have hlog' : Real.log (W/p)=Y*L := by
      rw [Real.log_div (by linarith : W≠0) hp0.ne']
      exact (div_mul_cancel₀ _ hL.ne').symm
    have hu := (directional_zeroth_high hq hY hW' hlog').2
    change sieveV q*J0Inclusive (W/p) ≤ (coefficient+65/10^6)*Y^2+3/10^6
    nlinarith only [hu]
  have hsum : weightedJWindow q W g ≤ weightedJWindow q W f+
      (3/10^6)*firstMass P jWeight := by
    unfold weightedJWindow firstMass
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hn := ((mem_primeJWindow (by linarith : 0 ≤ W)).mp hp).2.1
    have hq5' : (5:ℝ) ≤ q := by exact_mod_cast hq5
    have hj := jWeight_nonneg (by exact_mod_cast (show (3:ℝ) ≤ p by linarith))
    nlinarith only [mul_le_mul_of_nonneg_left (hg p hp) hj]
  have hs := signed_pair_identity hq5 (by linarith : 0 ≤ W) hW3
  have hgap := (arithmetic_signed_gap hq6 (show X ≤ 5 by linarith)).1
  have hm := (abs_le.mp (first_moment_error_high hq hx)).2
  change weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)-L^2*momentShape X ≤
    (6/1000000)*((X-1)*L)^2 at hm
  have hmn : weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)/L^2 ≤
      momentShape X+(6/1000000)*(X-1)^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    linarith only [hm]
  have hf : weightedJWindow q W f = (coefficient+65/10^6)*(weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)/L^2) := by
    unfold weightedJWindow f
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hcut : (q:ℝ)≤W := by
    simpa only [W,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le hx
  have hP := (abs_le.mp (mass_error_high hq hcut)).2
  rw [jWindowModel,hlog,Real.log_mul (by linarith : X≠0) hL.ne'] at hP
  have hlogX := Real.log_le_sub_one_of_pos (by linarith : 0<X/2)
  rw [Real.log_div (by linarith : X≠0) (by norm_num)] at hlogX
  have hmass : firstMass P jWeight ≤ 2 := by
    dsimp [P]
    linarith only [hP,hlogX,ht,Real.log_two_lt_d9]
  have hc : 0 ≤ coefficient+65/10^6 := by unfold coefficient; positivity
  have hc' : coefficient+65/10^6 ≤ 158/1000 := by unfold coefficient; linarith only [initial_coefficient.2]
  have h₁ := mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ)≤3/10^6)
  have h₂ := mul_le_mul_of_nonneg_left hmn hc
  have h₃ := mul_le_mul_of_nonneg_right hc' (sq_nonneg (X-1))
  change 0 ≤ arithmetic q X-Pass101.signedFour q W at hgap
  change Pass101.signedFour q W = sieveV q*J0Inclusive W-weightedJWindow q W g+pairLayer q W at hs
  unfold firstLayerFloor
  nlinarith only [h₀,hs,hgap,hsum,h₁,h₂,h₃,hf,sq_nonneg (X-1)]

theorem pair_layer_nonnegative {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ))
    {W : ℝ} (hW : 0 ≤ W) : 0 ≤ pairLayer q W := by
  unfold pairLayer
  apply Finset.sum_nonneg
  intro ds hds
  have hs := (Finset.mem_powersetCard.mp hds).1
  apply mul_nonneg _ (mul_nonneg (sieveV_pos q).le (J0Inclusive_nonneg _))
  apply Finset.prod_nonneg
  intro p hp
  have hq' : (3:ℝ) ≤ q := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hpq := ((mem_primeJWindow hW).mp (hs hp)).2.1
  exact jWeight_nonneg (by exact_mod_cast (hq'.trans hpq))

end
end TwinJacobsthal.Pass136
