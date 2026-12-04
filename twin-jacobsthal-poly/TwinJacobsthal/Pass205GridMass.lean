import TwinJacobsthal.Pass205Grid

namespace TwinJacobsthal.Pass205
open Pass173
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6500000

private theorem real_cut_lower {N q d : ℕ} (hq : 0<q) (hd : q≤d) (hMax : d≤257*q) :
    (N:ℝ)/257 ≤ gridCut N q d := by
  have hd₀ : (0:ℝ)<d := by exact_mod_cast hq.trans_le hd
  have hD : (d:ℝ)≤257*(q:ℝ) := by exact_mod_cast hMax
  apply (le_div_iff₀ hd₀).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hD (show (0:ℝ)≤N/257 by positivity)]

/-- The certified Chebyshev slopes hold throughout the enlarged grid. -/
theorem grid_mass_enclosure {N q d : ℕ} (hN : 812≤Real.log (N:ℝ)) (hq : 0<q)
    (hd : q≤d) (hMax : d≤257*q) :
    (393713/400000:ℝ)*gridCut N q d-1 ≤ gridTheta N q d ∧
      gridTheta N q d ≤ (10157143/10000000:ℝ)*gridCut N q d := by
  let r := gridCut N q d
  let m := ⌊r⌋₊
  have hNlarge := large_N (by linarith only [hN] : 800≤Real.log (N:ℝ))
  have hNR : (32768000000:ℝ)≤N := by exact_mod_cast hNlarge
  have hdR : (0:ℝ)<d := by exact_mod_cast hq.trans_le hd
  have hr : 0≤r := by unfold r gridCut; positivity
  have hrlo := real_cut_lower (N:=N) hq hd hMax
  have hf₁ : r<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have hf₂ : (m:ℝ)≤r := Nat.floor_le hr
  have hmN : (N:ℝ)/258≤m := by change (N:ℝ)/257≤r at hrlo; linarith only [hrlo,hf₁,hNR]
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)/258) hmN
  rw [Real.log_div (by positivity : (N:ℝ)≠0) (by norm_num)] at hl
  have h258 := Real.log_le_log (by norm_num : (0:ℝ)<258) (by norm_num : (258:ℝ)≤2^9)
  rw [Real.log_pow] at h258
  norm_num only [Nat.cast_ofNat] at h258
  have hm : 800≤Real.log (m:ℝ) := by linarith only [hl,h258,hN,Real.log_two_lt_d9]
  obtain ⟨hlo,hhi⟩ := chebyshev_enclosure hm
  change (393713/400000:ℝ)*r-1 ≤ Pass100.primeLogBefore (m+1) ∧ _
  exact ⟨by linarith only [hlo,hf₁],hhi.trans (mul_le_mul_of_nonneg_left hf₂ (by norm_num))⟩

/-- A log-ratio estimate keeps the same interval slope on the finer grid. -/
theorem grid_mass_difference {N q d e : ℕ} (hN : 812≤Real.log (N:ℝ)) (hq : 0<q)
    (hd : q≤d) (hde : d<e) (hMax : e≤257*q) (he17 : e≤2^17) :
    0≤gridTheta N q d-gridTheta N q e ∧
      gridTheta N q d-gridTheta N q e ≤ (203/100:ℝ)*(gridCut N q d-gridCut N q e) := by
  let X := gridCut N q d
  let x := gridCut N q e
  let y := X-x
  have hNlarge := large_N (by linarith only [hN] : 800≤Real.log (N:ℝ))
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd₀ : (0:ℝ)<d := by exact_mod_cast hq.trans_le hd
  have he₀ : (0:ℝ)<e := hd₀.trans (by exact_mod_cast hde)
  have hx : 0≤x := by unfold x gridCut; positivity
  have hX : 0<X := by unfold X gridCut; positivity
  have hyEq : y = X*((e:ℝ)-d)/e := by
    dsimp only [y,x,X,gridCut]
    field_simp [hd₀.ne',he₀.ne']
    ring
  have hy : X/e≤y := by
    rw [hyEq]
    apply div_le_div_of_nonneg_right _ he₀.le
    have hDiff : (d:ℝ)+1≤e := by exact_mod_cast (Nat.succ_le_of_lt hde)
    nlinarith only [mul_le_mul_of_nonneg_left (show 1≤(e:ℝ)-d by linarith only [hDiff]) hX.le]
  have hy₀ : 0<y := (div_pos hX he₀).trans_le hy
  have hlX := Real.log_le_log (by positivity : 0<(N:ℝ)/257)
    (real_cut_lower hq hd (hde.le.trans hMax) : (N:ℝ)/257≤X)
  rw [Real.log_div hN₀.ne' (by norm_num)] at hlX
  have h257 := Real.log_le_log (by norm_num : (0:ℝ)<257) (by norm_num : (257:ℝ)≤2^9)
  rw [Real.log_pow] at h257
  norm_num only [Nat.cast_ofNat] at h257
  have hlogX : 805≤Real.log X := by linarith only [hlX,h257,hN,Real.log_two_lt_d9]
  have hle := Real.log_le_log he₀ (show (e:ℝ)≤(2:ℝ)^17 by exact_mod_cast he17)
  rw [Real.log_pow] at hle
  norm_num only [Nat.cast_ofNat] at hle
  have hlogE : Real.log (e:ℝ)≤12 := by linarith only [hle,Real.log_two_lt_d9]
  have hlogY := Real.log_le_log (div_pos hX he₀) hy
  rw [Real.log_div hX.ne' he₀.ne'] at hlogY
  have hy50 : 50<y := by
    have h := (Real.le_log_iff_exp_le hy₀).mp (show (50:ℝ)≤Real.log y by linarith only [hlogY,hlogX,hlogE])
    have hb := Real.pow_div_factorial_le_exp (x:=(50:ℝ)) (by norm_num) 2
    norm_num [Nat.factorial] at hb
    linarith only [h,hb]
  have hfactor : 2*Real.log (x+y)/(Real.log y+969/400) ≤ (203/100:ℝ) := by
    rw [show x+y=X by unfold y; ring]
    apply (div_le_iff₀ (by linarith only [hlogX,hlogY,hlogE] : 0<Real.log y+969/400)).mpr
    linarith only [hlogX,hlogE,hlogY]
  have h := Pass203.prime_log_before_sub hx (show x≤X by linarith only [show 0<X-x from hy₀])
  change gridTheta N q d-gridTheta N q e = _ at h
  rw [h]
  exact ⟨Finset.sum_nonneg (fun p hp => Real.log_nonneg
    (by exact_mod_cast (BrunTitchmarsh.mem_primeInterval.mp hp).1.one_le)),
    Pass203.prime_log_interval_le_of_ratio hx hy50 hfactor⟩

end
end TwinJacobsthal.Pass205
