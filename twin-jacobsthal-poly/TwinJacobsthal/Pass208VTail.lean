import TwinJacobsthal.Pass208Density
import TwinJacobsthal.Pass200Chebyshev

namespace TwinJacobsthal.Pass208
open Pass100Replay Pass168 Pass173
open scoped BigOperators
noncomputable section

theorem chebyshev_after_log49 {N : ℕ} (hlog : 49≤Real.log (N:ℝ)) :
    (981611/1000000:ℝ)*N≤Pass100.primeLogBefore (N+1) ∧
      Pass100.primeLogBefore (N+1)≤(1018348/1000000:ℝ)*N := by
  have hN := Pass207.large_index hlog
  have hN₀ : 0<N := by omega
  have hD := Pass200.signed_two_band_discrepancy (C₁ := 246/100) (C₂ := 246/100) (T := 111/100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu huv => by simpa only [ite_self] using Pass200.band_mass_after_log49 hlog hN₀ hu huv)
    (Pass105.theta_upper (by omega : 2000000 ≤ N/16384))
  dsimp only at hD
  have hsplit := weighted_log_factorial_split N
  have hP := abs_le.mp (Pass200.prime_power_error hN₀)
  have hS := abs_le.mp (weighted_factorial_stirling_error (N:=N) (by omega))
  have hsc := stirling_constant_enclosure
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have hsl := mul_le_mul_of_nonneg_right hsc.1 hn
  have hsu := mul_le_mul_of_nonneg_right hsc.2 hn
  have ha := Pass200.absorbed_error hN₀ hlog
  exact ⟨by linarith only [hsplit,hD.2,hP.2,hS.1,hsl,ha,hn],
    by linarith only [hsplit,hD.1,hP.1,hS.2,hsu,ha,hn]⟩

theorem prime_log_error_after_log49 {N : ℕ} (hN : 49≤Real.log (N:ℝ)) :
    (-144255/100000:ℝ)≤primeLogError N ∧ primeLogError N≤(-123517/100000:ℝ) := by
  have h := prime_log_error_of_chebyshev hN (chebyshev_after_log49 hN)
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem tail49_cutoffs {z : ℝ} (hz : Real.exp 49+1 ≤ z) :
    Real.exp 49 ≤ z-1 ∧ 49 ≤ Real.log (z-1) ∧ 1000000000 ≤ z-1 := by
  have hx : Real.exp 49 ≤ z-1 := by linarith only [hz]
  have hL := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hL
  have hBig := Real.pow_div_factorial_le_exp (x:=(49:ℝ)) (by norm_num) 9
  norm_num [Nat.factorial] at hBig
  exact ⟨hx,hL,by linarith only [hx,hBig]⟩

/-- The finite-width estimate transfers the smoothed prime-log enclosure to the real cutoff. -/
theorem reciprocal_error_after_exp49 {z : ℝ} (hz : Real.exp 49+1 ≤ z) :
    |primeReciprocalError z| ≤ (4233/1000000:ℝ) := by
  obtain ⟨h49e,h49,hbig⟩ := tail49_cutoffs hz
  have hc : 3 ≤ ⌈z⌉₊ := by
    exact_mod_cast (show (3:ℝ) ≤ z by linarith only [hbig]).trans (Nat.le_ceil z)
  let N := ⌈z⌉₊-3+2
  have hNN : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNz : z-1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← hNN,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hl : (49:ℝ) ≤ Real.log N :=
    h49.trans (Real.log_le_log (by linarith only [hbig]) hNz)
  have hnum : (20738/100000:ℝ)+1/(N:ℝ) ≤ 207381/1000000 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000000) (hbig.trans hNz)
    linarith only [h]
  have h := primeReciprocalError_ceil_of_log_bounds (a:=(-144255/100000:ℝ))
    (b:=(-123517/100000:ℝ)) (by linarith only [hbig] : 3≤z)
    (fun j hj =>
      have hNj := h49e.trans (hNz.trans (by exact_mod_cast hj))
      prime_log_error_after_log49 ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hNj)).mpr hNj))
  change _ ≤ ((-123517/100000:ℝ)-(-144255/100000:ℝ)+1/(N:ℝ))/Real.log N at h
  have hfrac : (207381/1000000:ℝ)/49≤4233/1000000 := by norm_num
  exact h.trans ((div_le_div_of_nonneg_right (by linarith only [hnum]) (by linarith only [hl])).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl).trans hfrac))

theorem mertens_upper_after_exp49 {z : ℝ} (hz : Real.exp 49+1 ≤ z) :
    mertensProduct z*Real.log z ≤ 5638745/10000000 := by
  obtain ⟨_,_,hbig⟩ := tail49_cutoffs hz
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000000) hbig
  have hM := mertensProduct_log_upper_of_prime_error (by linarith only [hbig] : 1<z)
    (abs_le.mp (reciprocal_error_after_exp49 hz)).1
  have harg : -Real.eulerMascheroniConstant+4233/1000000+1/(z-1) ≤
      -(57292358/100000000:ℝ) := by
    linarith only [e,Pass103.gamma_tight.1]
  have hexp : Real.exp (-(57292358/100000000:ℝ)) ≤ 5638745/10000000 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(57292358/100000000:ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  exact hM.trans ((Real.exp_le_exp.mpr harg).trans hexp)

/-- Convert a Mertens bound into a common upper bound for both prime cutoffs. -/
theorem upper_both_of_mertens_upper_from_40000 {z M : ℝ} (hbig : 40000≤z)
    (hM : mertensProduct z*Real.log z≤M) :
    sieveV z*(Real.log z)^2≤12*(66016325/100000000:ℝ)*M^2 ∧
      sieveVInclusive z*(Real.log z)^2≤12*(66016325/100000000:ℝ)*M^2 := by
  have hz3 : 3<z := by linarith only [hbig]
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊)
    (by exact_mod_cast (show (40000:ℝ)≤z by linarith only [hbig]).trans (Nat.le_ceil z))).2
  have hv := (sieveV_log_sq_enclosure hz3 (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith only [hz3])))
    hM _ (le_refl ⌈z⌉₊)).2
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg M))
    (by norm_num : (0:ℝ)≤12)
  have hV : sieveV z*(Real.log z)^2≤12*(66016325/100000000:ℝ)*M^2 := by
    linarith only [hv,h]
  exact ⟨hV,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans hV⟩

theorem upper_both_of_mertens_upper {z M : ℝ} (hbig : 1000000000≤z-1)
    (hM : mertensProduct z*Real.log z≤M) :
    sieveV z*(Real.log z)^2≤12*(66016325/100000000:ℝ)*M^2 ∧
      sieveVInclusive z*(Real.log z)^2≤12*(66016325/100000000:ℝ)*M^2 :=
  upper_both_of_mertens_upper_from_40000 (by linarith only [hbig]) hM

/-- The manuscript's upper constant starting at exp(49)+1, for both
prime cutoff conventions. -/
theorem upper_both_after_exp49 {z : ℝ} (hz : Real.exp 49+1 ≤ z) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  obtain ⟨hl,hu⟩ := upper_both_of_mertens_upper (tail49_cutoffs hz).2.2 (mertens_upper_after_exp49 hz)
  exact ⟨hl.trans (by norm_num),hu.trans (by norm_num)⟩

theorem v_band_finite_or_exp49 {z : ℝ} (hz : 19 ≤ z)
    (h : z ≤ 21400000 ∨ Real.exp 49+1 ≤ z) : Pass96.VBand z := by
  rcases h with h | h
  · exact Pass199.v_band_finite_or_tail hz (Or.inl h)
  · exact ⟨(Pass100.lower_both_global hz).2,(upper_both_after_exp49 h).1⟩

theorem v_band_all_ge_19_of_mid_gap
    (hMid : ∀ z : ℝ, 21400000 < z → z < Real.exp 49+1 →
      sieveV z*(Real.log z)^2 ≤ 2518824/1000000)
    {z : ℝ} (hz : 19 ≤ z) : Pass96.VBand z := by
  by_cases h : z ≤ 21400000 ∨ Real.exp 49+1 ≤ z
  · exact v_band_finite_or_exp49 hz h
  · exact ⟨(Pass100.lower_both_global hz).2,
      hMid z (lt_of_not_ge (fun hh => h (Or.inl hh))) (lt_of_not_ge (fun hh => h (Or.inr hh)))⟩

end
end TwinJacobsthal.Pass208
