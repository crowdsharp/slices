import TwinJacobsthal.Pass208VTail
import TwinJacobsthal.Pass212SmoothMass

namespace TwinJacobsthal.Pass212
open Pass100Replay
noncomputable section

private theorem tail199div10_cutoffs {z : ℝ} (hz : Real.exp (199/10)+1 ≤ z) :
    Real.exp (199/10) ≤ z-1 ∧ 199/10 ≤ Real.log (z-1) ∧ 400000000 ≤ z-1 := by
  have hx : Real.exp (199/10) ≤ z-1 := by linarith only [hz]
  have hL := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hL
  exact ⟨hx,hL,by linarith only [hx,exp199div10_large]⟩

/-- The finite-width estimate transfers the smoothed prime-log enclosure to the real cutoff. -/
theorem reciprocal_error_after_exp199div10 {z : ℝ} (hz : Real.exp (199/10)+1 ≤ z) :
    |primeReciprocalError z| ≤ (4242/1000000:ℝ) := by
  obtain ⟨hcut,hlog,hbig⟩ := tail199div10_cutoffs hz
  have hc : 3 ≤ ⌈z⌉₊ := by
    exact_mod_cast (show (3:ℝ) ≤ z by linarith only [hbig]).trans (Nat.le_ceil z)
  let N := ⌈z⌉₊-3+2
  have hNN : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNz : z-1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← hNN,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hl : (199/10:ℝ) ≤ Real.log N :=
    hlog.trans (Real.log_le_log (by linarith only [hbig]) hNz)
  have hnum : (8440/100000:ℝ)+1/(N:ℝ) ≤ 84411/1000000 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<400000000) (hbig.trans hNz)
    linarith only [h]
  have h := primeReciprocalError_ceil_of_log_bounds (a:=(-137669/100000:ℝ))
    (b:=(-129229/100000:ℝ)) (by linarith only [hbig] : 3≤z)
    (fun j hj =>
      have hNj := hcut.trans (hNz.trans (by exact_mod_cast hj))
      prime_log_error_after_exp199div10 hNj)
  change _ ≤ ((-129229/100000:ℝ)-(-137669/100000:ℝ)+1/(N:ℝ))/Real.log N at h
  have hfrac : (84411/1000000:ℝ)/(199/10)≤4242/1000000 := by norm_num
  exact h.trans ((div_le_div_of_nonneg_right (by linarith only [hnum]) (by linarith only [hl])).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl).trans hfrac))

theorem mertens_upper_after_exp199div10 {z : ℝ} (hz : Real.exp (199/10)+1 ≤ z) :
    mertensProduct z*Real.log z≤563864/1000000 := by
  obtain ⟨_,_,hbig⟩ := tail199div10_cutoffs hz
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<400000000) hbig
  have hM := mertensProduct_log_upper_of_prime_error (by linarith only [hbig] : 1<z)
    (abs_le.mp (reciprocal_error_after_exp199div10 hz)).1
  have harg : -Real.eulerMascheroniConstant+4242/1000000+1/(z-1)≤
      -(57295456/100000000:ℝ) := by
    linarith only [e,Pass103.gamma_tight.1]
  have hexp : Real.exp (-(57295456/100000000:ℝ))≤563864/1000000 := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(57295456/100000000:ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  exact hM.trans ((Real.exp_le_exp.mpr harg).trans hexp)

/-- The smaller cutoff also supports a sharper numerical upper constant. -/
theorem upper_both_after_exp199div10 {z : ℝ} (hz : Real.exp (199/10)+1 ≤ z) :
    sieveV z*(Real.log z)^2≤2518729/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518729/1000000 := by
  obtain ⟨hl,hu⟩ := Pass208.upper_both_of_mertens_upper_from_40000
    (by linarith only [(tail199div10_cutoffs hz).2.2])
    (mertens_upper_after_exp199div10 hz)
  exact ⟨hl.trans (by norm_num),hu.trans (by norm_num)⟩

end
end TwinJacobsthal.Pass212
