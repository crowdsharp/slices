import Pass97.LowerCriterion

namespace Subcubic.Pass97
open Pass95 Pass96 Oppermann
open scoped BigOperators

theorem kernel_bound {v a s l m b K : ℝ} (hv : 1<v) (ha : 0<a) (hs : 0<s)
    (hl : 0<l) (hlz : l ≤ a*Real.log v) (hm : m ≤ 1-1/(2*l^2)) (hm0 : 0≤m)
    (hb : b ≤ (2*Real.log (s-1)-3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*
      Real.exp (2-s))/s) (hb0 : 0≤b) (hK : K*a ≤ m*b) :
    K/Real.log v ≤ lowerSieveKernel Real.eulerMascheroniConstant (7/25000) 110 (v^a) ((v^a)^s) := by
  have hlv := Real.log_pos hv
  have hv0 := zero_lt_one.trans hv
  have hlogz := Real.log_rpow hv0 a
  have hzp := Real.rpow_pos_of_pos hv0 a
  have hzlog : 0 < Real.log (v^a) := by rw [hlogz]; positivity
  have hsq := pow_le_pow_left₀ hl.le hlz 2
  have hzfac : m ≤ 1-1/(2*(Real.log (v^a))^2) := by
    rw [hlogz]
    exact hm.trans (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤2))) _)
  have hprod := mul_le_mul hzfac hb hb0 (hm0.trans hzfac)
  unfold lowerSieveKernel
  rw [Real.log_rpow hzp s, mul_div_cancel_right₀ _ hzlog.ne']
  calc
    _ ≤ (m*b)/Real.log (v^a) := by
      rw [hlogz]
      apply (div_le_div_iff₀ hlv (mul_pos ha hlv)).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK hlv.le
    _ ≤ _ := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hzlog.le)

/-- Bound the elementary remainder on the whole half-line from its lower endpoint. -/
theorem remainder_bound {x s a N L H E B : ℝ} (hx : 1 ≤ x)
    (hn : 1<N) (hv : N ≤ X x) (ha : 0<a) (hs : 2≤s) (hz : 100000 ≤ (X x)^a)
    (hl : 0≤L) (hlN : L ≤ Real.log N) (huN : Real.log N ≤ H)
    (hδ : 0 < 5/9-a*s) (hdec : 1 < (5/9-a*s)*L)
    (he : Real.exp (-((5/9-a*s)*L)) ≤ E)
    (hB : (444445/1000000)*(4/9)*E*H ≤ B) :
    (4/9)*(((X x)^a)^s)+8/9 ≤ B*countScale x := by
  let v := X x
  let δ := 5/9-a*s
  have hv1 : 1 < v := hn.trans_le hv
  have hv0 := zero_lt_one.trans hv1
  have hN0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hv1
  have hδN := mul_le_mul_of_nonneg_left hlN hδ.le
  have hpow : N^(-δ) ≤ E := by
    rw [Real.rpow_def_of_pos hN0]
    exact (Real.exp_le_exp.mpr (by dsimp [δ]; linarith only [hδN])).trans he
  have hdecay : v^(-δ)*Real.log v ≤ E*H := by
    have h := decay_log_le_endpoint (ρ := 1) le_rfl hN0 hδ (hdec.trans_le hδN) hv
    simp only [one_mul] at h
    exact h.trans (mul_le_mul hpow huN (Real.log_nonneg hn.le) ((Real.rpow_nonneg hN0.le _).trans hpow))
  have hprod : v^(a*s)*Real.log v ≤ (E*H)*v^(5/9:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hdecay (Real.rpow_nonneg hv0.le (5/9:ℝ))
    calc
      _ = (v^(-δ)*Real.log v)*v^(5/9:ℝ) := by
        rw [mul_right_comm, ← Real.rpow_add hv0]
        dsimp [δ]; ring_nf
      _ ≤ _ := h
  have hzpow : ((X x)^a)^s = v^(a*s) := (Real.rpow_mul hv0.le _ _).symm
  have hlarge : (100000:ℝ)^2 ≤ ((X x)^a)^s := by
    have hz' : 1 ≤ (X x)^a := le_trans (by norm_num) hz
    exact (pow_le_pow_left₀ (by norm_num) hz 2).trans (by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hz' hs)
  rw [hzpow] at hlarge ⊢
  have herr : (4/9)*v^(a*s)+8/9 ≤ (444445/1000000)*v^(a*s) := by linarith only [hlarge]
  have hid : x^((9/4:ℝ)-1) = v^(5/9:ℝ) := by
    dsimp [v, X]; rw [← Real.rpow_mul (by linarith : 0≤x)]
    norm_num
  unfold countScale
  rw [hid]
  change _ ≤ B*((9/4)*v^(5/9:ℝ)/Real.log v)
  apply herr.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤444445/1000000)
  have h' := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hv0.le (5/9:ℝ))
  linarith only [h,h']

end Subcubic.Pass97
