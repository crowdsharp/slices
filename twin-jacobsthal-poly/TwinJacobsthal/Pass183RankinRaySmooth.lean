import TwinJacobsthal.Pass180RankinPrimeTail

namespace TwinJacobsthal.Pass183
open scoped BigOperators
open Pass178 Pass179 Pass180

/-- The integer cutoff implements the manuscript's weak inequality p ≤ y. -/
noncomputable def rankinSmoothCutoff (x : ℕ) : ℕ := ⌊Real.exp (rankinLogY x)⌋₊

private theorem log_six_hundred_le : Real.log 600 ≤ (32/5:ℝ) := by
  have hq : (600:ℚ) ≤ expLo16 (32/5) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hr
  have he := (exp_enclosure16 (r:=32/5) (by norm_num) (by norm_num)).1
  push_cast at he
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (hr.trans he)

theorem rankin_ray_smooth_inputs {x : ℕ} (hx : 600 ≤ Real.log (x:ℝ)) :
    20 ≤ rankinLogY x ∧ rankinLogY x ≤ Real.log (x:ℝ) ∧
      0 ≤ rankinEta x ∧ rankinEta x/rankinLogY x ≤ 1/3 := by
  let L := Real.log (x:ℝ)
  let l := Real.log L
  let m := Real.log l
  have hL : 600 ≤ L := hx
  have hL₀ : 0 < L := by linarith only [hL]
  have hl : 3 ≤ l := by
    apply (Real.le_log_iff_exp_le hL₀).mpr
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat,mul_one] at h
    linarith only [h,hL]
  have hl₀ : 0 < l := by linarith only [hl]
  have hm : 1 ≤ m :=
    (Real.le_log_iff_exp_le hl₀).mpr (Real.exp_one_lt_d9.le.trans (by linarith only [hl]))
  have hm' : m ≤ l := Real.log_le_self hl₀.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hL₀ (by norm_num : (0:ℝ)<600))
  rw [Real.log_div hL₀.ne' (by norm_num)] at hlog
  have hmul := mul_le_mul_of_nonneg_right
    (by norm_num : (1:ℝ)/600 ≤ 1/80) (sub_nonneg.mpr hL)
  have hl' : l ≤ L/80 := by
    have h : l - Real.log 600 ≤ L/600-1 := hlog
    linarith only [h,hmul,log_six_hundred_le]
  have hY : rankinLogY x = L*m/(4*l) := rfl
  have hη : rankinEta x = (3/4)*m := rfl
  have hY₀ : 20 ≤ rankinLogY x := by
    rw [hY,le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hm hL₀.le
    linarith only [h,hl']
  have hY₁ : rankinLogY x ≤ L := by
    rw [hY,div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hm' hL₀.le
    nlinarith only [h,mul_nonneg hL₀.le hl₀.le]
  refine ⟨hY₀,hY₁,?_,?_⟩
  · rw [hη]
    exact mul_nonneg (by norm_num) (by linarith only [hm])
  · have he : rankinEta x/rankinLogY x = 3*l/L := by
      rw [hY,hη]
      have hm₀ : 0 < m := by linarith only [hm]
      field_simp [hL₀.ne',hl₀.ne',hm₀.ne']
      <;> ring
    rw [he,div_le_iff₀ hL₀]
    linarith only [hl',hL]

private theorem rankin_exp_twenty : (4000000:ℝ) ≤ Real.exp 20 := by
  have h := Real.sum_le_exp_of_nonneg (x:=(20:ℝ)) (by norm_num) 13
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem rankin_ray_smooth_cutoff {x : ℕ} (hx : 600 ≤ Real.log (x:ℝ)) :
    4000000 ≤ rankinSmoothCutoff x ∧ rankinSmoothCutoff x ≤ x ∧
      Real.log (rankinSmoothCutoff x:ℝ) ≤ rankinLogY x := by
  obtain ⟨hy,hY,_,_⟩ := rankin_ray_smooth_inputs hx
  have hex := Real.exp_pos (rankinLogY x)
  have hN : 4000000 ≤ rankinSmoothCutoff x :=
    Nat.le_floor (rankin_exp_twenty.trans (Real.exp_le_exp.mpr hy))
  have hx₀ : 0 < (x:ℝ) := by
    by_contra h
    have hxz : (x:ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    norm_num [hxz] at hx
  have hNexp : (rankinSmoothCutoff x:ℝ) ≤ Real.exp (rankinLogY x) := Nat.floor_le hex.le
  refine ⟨hN,?_,?_⟩
  · have hi := hNexp.trans ((Real.exp_le_exp.mpr hY).trans_eq (Real.exp_log hx₀))
    exact_mod_cast hi
  · have hn₀ : 0 < (rankinSmoothCutoff x:ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.log_le_iff_le_exp hn₀).mpr hNexp

/-- The smooth part of the actual Rankin count on the large logarithmic ray.
The cutoff and both prime-moment hypotheses follow from the previously
checked finite-prime inequalities. -/
theorem rankin_ray_smooth_count {x : ℕ} (hx : 600 ≤ Real.log (x:ℝ)) :
    ((smoothTwinMembers (rankinLength x) (rankinSmoothCutoff x+1)).card:ℝ) ≤ rankinSmoothTerm x := by
  obtain ⟨ha,_,heta,hratio⟩ := rankin_ray_smooth_inputs hx
  obtain ⟨hN,_,hle⟩ := rankin_ray_smooth_cutoff hx
  exact rankin_smooth_pairs_large_cutoff (rankinLength x) hN
    (by linarith only [ha]) hle heta hratio

/-- The cofactor width is positive on the ray, even after rounding. -/
theorem rankin_ray_cofactor_width {x : ℕ} (hx : 600 ≤ Real.log (x:ℝ)) :
    0 < (rankinLength x+2)/(x+1) := by
  let L := Real.log (x:ℝ)
  let l := Real.log L
  let m := Real.log l
  let t := Real.sqrt (L/600)
  have hL : 600 ≤ L := hx
  have hL₀ : 0 < L := by linarith only [hL]
  have hl : 3 ≤ l := by
    apply (Real.le_log_iff_exp_le hL₀).mpr
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat,mul_one] at h
    linarith only [h,hL]
  have hl₀ : 0 < l := by linarith only [hl]
  have hm : 1 ≤ m :=
    (Real.le_log_iff_exp_le hl₀).mpr (Real.exp_one_lt_d9.le.trans (by linarith only [hl]))
  have ht : 1 ≤ t := by
    have hh : (1:ℝ) ≤ L/600 := by linarith only [hL]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have ht₂ : t^2 = L/600 := Real.sq_sqrt (by positivity)
  have ht₀ : 0 < t := by linarith only [ht]
  have hlog : l = Real.log 600 + 2*Real.log t := by
    change Real.log L = _
    have hh := Real.log_pow t 2
    norm_num only [Nat.cast_ofNat] at hh
    rw [← hh,ht₂,Real.log_div hL₀.ne' (by norm_num)]
    ring
  have hlt : l ≤ 7*t := by
    have hh := Real.log_le_sub_one_of_pos ht₀
    linarith only [hlog,hh,log_six_hundred_le,ht]
  have h₄ : l^4 ≤ 7^4*(L/600)^2 := by
    refine (pow_le_pow_left₀ hl₀.le hlt 4).trans_eq ?_
    rw [mul_pow,show t^4 = (t^2)^2 by ring,ht₂]
  have hscale : (10000:ℝ)*l^4 ≤ L^3 := by
    calc
      _ ≤ 10000*(7^4*(L/600)^2) := mul_le_mul_of_nonneg_left h₄ (by norm_num)
      _ = (10000*7^4/600^2)*L^2 := by ring
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg L)
      _ = _ := by ring
  have hscale' : l^4 ≤ (124/10^6:ℝ)*L^3 := by
    have h := mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 124/10^6)
    nlinarith only [h,pow_nonneg hl₀.le 4]
  have hlen : (x:ℝ) ≤ rankinLengthReal x := by
    change (x:ℝ) ≤ (124/10^6:ℝ)*(x:ℝ)*L^3*m^2/l^4
    apply (le_div_iff₀ (pow_pos hl₀ 4)).mpr
    have h₁ : (x:ℝ)*l^4 ≤ (x:ℝ)*((124/10^6:ℝ)*L^3) :=
      mul_le_mul_of_nonneg_left hscale' (by positivity)
    have h₂ : (1:ℝ) ≤ m^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hm 2
    have hh := mul_le_mul h₁ h₂ (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    convert hh using 1 <;> ring
  have hlen' : x ≤ rankinLength x := Nat.le_floor hlen
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega : 1*(x+1) ≤ rankinLength x+2)

end TwinJacobsthal.Pass183
