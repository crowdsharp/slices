import TwinJacobsthal.Pass208VTail
import TwinJacobsthal.Pass209SmoothMass

namespace TwinJacobsthal.Pass209
open Pass100Replay
noncomputable section

private theorem tail49_div_two_cutoffs {z : ℝ} (hz : Real.exp (49/2)+1 ≤ z) :
    Real.exp (49/2) ≤ z-1 ∧ 49/2 ≤ Real.log (z-1) ∧ 1000000000 ≤ z-1 := by
  have hx : Real.exp (49/2) ≤ z-1 := by linarith only [hz]
  have hL := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hL
  have hBig := Real.sum_le_exp_of_nonneg (x:=(49/2:ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ,Nat.factorial] at hBig
  exact ⟨hx,hL,by linarith only [hx,hBig]⟩

/-- The finite-width estimate transfers the smoothed prime-log enclosure to the real cutoff. -/
theorem reciprocal_error_after_exp49_div_two {z : ℝ} (hz : Real.exp (49/2)+1 ≤ z) :
    |primeReciprocalError z| ≤ (3834/1000000:ℝ) := by
  obtain ⟨hcut,hlog,hbig⟩ := tail49_div_two_cutoffs hz
  have hc : 3 ≤ ⌈z⌉₊ := by
    exact_mod_cast (show (3:ℝ) ≤ z by linarith only [hbig]).trans (Nat.le_ceil z)
  let N := ⌈z⌉₊-3+2
  have hNN : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNz : z-1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← hNN,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hl : (49/2:ℝ) ≤ Real.log N :=
    hlog.trans (Real.log_le_log (by linarith only [hbig]) hNz)
  have hnum : (9391/100000:ℝ)+1/(N:ℝ) ≤ 93911/1000000 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000000) (hbig.trans hNz)
    linarith only [h]
  have h := primeReciprocalError_ceil_of_log_bounds (a:=(-138366/100000:ℝ))
    (b:=(-128975/100000:ℝ)) (by linarith only [hbig] : 3≤z)
    (fun j hj =>
      have hNj := hcut.trans (hNz.trans (by exact_mod_cast hj))
      prime_log_error_after_exp49_div_two hNj)
  change _ ≤ ((-128975/100000:ℝ)-(-138366/100000:ℝ)+1/(N:ℝ))/Real.log N at h
  have hfrac : (93911/1000000:ℝ)/(49/2)≤3834/1000000 := by norm_num
  exact h.trans ((div_le_div_of_nonneg_right (by linarith only [hnum]) (by linarith only [hl])).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl).trans hfrac))

theorem mertens_upper_after_exp49_div_two {z : ℝ} (hz : Real.exp (49/2)+1 ≤ z) :
    mertensProduct z*Real.log z≤5636271/10000000 := by
  obtain ⟨_,_,hbig⟩ := tail49_div_two_cutoffs hz
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000000) hbig
  have hM := mertensProduct_log_upper_of_prime_error (by linarith only [hbig] : 1<z)
    (abs_le.mp (reciprocal_error_after_exp49_div_two hz)).1
  have harg : -Real.eulerMascheroniConstant+3834/1000000+1/(z-1)≤
      -(57336257/100000000:ℝ) := by
    linarith only [e,Pass103.gamma_tight.1]
  have hexp : Real.exp (-(57336257/100000000:ℝ))≤5636271/10000000 := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(57336257/100000000:ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  exact hM.trans ((Real.exp_le_exp.mpr harg).trans hexp)

/-- The smaller cutoff also supports a sharper numerical upper constant. -/
theorem upper_both_after_exp49_div_two {z : ℝ} (hz : Real.exp (49/2)+1 ≤ z) :
    sieveV z*(Real.log z)^2≤2516613/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2516613/1000000 := by
  obtain ⟨hl,hu⟩ := Pass208.upper_both_of_mertens_upper (tail49_div_two_cutoffs hz).2.2
    (mertens_upper_after_exp49_div_two hz)
  exact ⟨hl.trans (by norm_num),hu.trans (by norm_num)⟩

private theorem log20m_lower : (1681/100:ℝ)≤Real.log 20000000 := by
  have h := Subcubic.Pass122.ledger20000000.coarse.llo
  norm_num [Subcubic.Pass110.val,Subcubic.Pass110.precision] at h
  exact le_trans (by norm_num) h

/-- Monotonicity and a sharper log increment extend the endpoint of the finite range. -/
theorem v_upper_20000000_to_21483200 {z : ℝ} (hz : 20000000≤z) (hZ : z≤21483200) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  have he := Real.sum_le_exp_of_nonneg (x:=(7154/100000:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hratio : z/20000000≤Real.exp (7154/100000) := by linarith only [hZ,he]
  have hLog := Real.log_le_log (div_pos (by linarith only [hz]) (by norm_num : (0:ℝ)<20000000)) hratio
  rw [Real.log_div (by linarith only [hz]) (by norm_num),Real.log_exp] at hLog
  let c : ℝ := 1+(7154/100000)/(1681/100)
  have h₁ : Real.log z≤c*Real.log 20000000 := by
    unfold c
    linarith only [hLog,log20m_lower]
  have h₀ : 0≤Real.log z := Real.log_nonneg (by linarith only [hz])
  have hU : sieveV z*(Real.log z)^2≤2518824/1000000 := calc
    _ ≤ sieveV 20000000*(c*Real.log 20000000)^2 :=
      mul_le_mul (sieveV_antitone hz) (pow_le_pow_left₀ h₀ h₁ 2)
        (sq_nonneg _) (sieveV_pos _).le
    _ = c^2*(sieveV 20000000*(Real.log 20000000)^2) := by ring
    _ ≤ c^2*(249752/100000) :=
      mul_le_mul_of_nonneg_left (Pass199.v_upper_200000_to_20000000 (by norm_num) le_rfl).1 (sq_nonneg _)
    _ ≤ _ := by norm_num [c]
  exact ⟨hU,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans hU⟩

theorem v_band_finite_or_exp49_div_two {z : ℝ} (hz : 19≤z)
    (h : z≤21483200 ∨ Real.exp (49/2)+1≤z) : Pass96.VBand z := by
  rcases h with h | h
  · by_cases hZ : z≤20000000
    · exact Pass199.v_band_19_to_20000000 hz hZ
    · exact ⟨(Pass100.lower_both_global hz).2,(v_upper_20000000_to_21483200 (le_of_not_ge hZ) h).1⟩
  · exact ⟨(Pass100.lower_both_global hz).2,
      (upper_both_after_exp49_div_two h).1.trans (by norm_num)⟩

theorem v_band_all_ge_19_of_mid_gap
    (hMid : ∀ z : ℝ, 21483200<z → z<Real.exp (49/2)+1 →
      sieveV z*(Real.log z)^2≤2518824/1000000)
    {z : ℝ} (hz : 19≤z) : Pass96.VBand z := by
  by_cases h : z≤21483200 ∨ Real.exp (49/2)+1≤z
  · exact v_band_finite_or_exp49_div_two hz h
  · exact ⟨(Pass100.lower_both_global hz).2,
      hMid z (lt_of_not_ge (fun hh => h (Or.inl hh))) (lt_of_not_ge (fun hh => h (Or.inr hh)))⟩

end
end TwinJacobsthal.Pass209
