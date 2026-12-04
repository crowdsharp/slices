import TwinJacobsthal.Pass109VTail
import TwinJacobsthal.Pass103Constant

set_option maxHeartbeats 4000000
namespace TwinJacobsthal.Pass121
open Goldbach.ArithmeticSupports
noncomputable section

/-- Retain the fractional prime-log bounds without the earlier 0.666 rounding. -/
theorem reciprocal_error {z : ℝ} (hz : 100000000000010 ≤ z) :
    |Pass100Replay.primeReciprocalError z| ≤ (665701/1000000)/Real.log (z-1) := by
  have hc : 100000000000010 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  let N : ℕ := ⌈z⌉₊-3+2
  have hN : 100000000000000 ≤ N := by dsimp [N]; omega
  have he : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNr : (1000000:ℝ) ≤ N := by exact_mod_cast (show 1000000 ≤ N by omega)
  have hNz : z-1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← he] at h
    push_cast at h
    linarith
  have hl : 0 < Real.log (z-1) := Real.log_pos (by linarith)
  have hlog : Real.log (z-1) ≤ Real.log N := Real.log_le_log (by linarith) hNz
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000) hNr
  have hn : (-(968/1000):ℝ)-(-(16337/10000))+1/(N:ℝ) ≤ 665701/1000000 := by
    linarith only [hi]
  have h := Pass100Replay.primeReciprocalError_ceil_of_log_bounds
    (a:=-(16337/10000:ℝ)) (b:=(-(968/1000):ℝ)) (by linarith : 3 ≤ z) (by
      intro k hk
      have hkN := hN.trans hk
      unfold Pass100Replay.primeLogError Pass100Replay.primeLogPartial
      constructor <;> linarith only [Pass109.prime_log_mass_lower (N:=k) (by omega),
        Pass105.prime_log_mass_upper_fractional (by omega : 4000000 ≤ k)])
  exact h.trans ((div_le_div_of_nonneg_right hn (hl.trans_le hlog).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hl hlog))

/-- Direct rational Taylor certificate for the Mertens factor. -/
theorem mertens_upper_after_exp1551 {z : ℝ} (hz : Real.exp (1551/10)+1 ≤ z) :
    mertensProduct z*Real.log z ≤ 5638745/10000000 := by
  have he := Real.sum_le_exp_of_nonneg (x:=(1551/10:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hzbig : 100000000000010 ≤ z := by linarith only [hz,he]
  have hlog : 1551/10 ≤ Real.log (z-1) := by
    simpa using Real.log_le_log (Real.exp_pos _) (show Real.exp (1551/10) ≤ z-1 by linarith)
  have er := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 665701/1000000)
    (by norm_num : (0:ℝ) < 1551/10) hlog
  have e1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100000000000000)
    (show (100000000000000:ℝ) ≤ z-1 by linarith)
  have hM := Pass100Replay.mertensProduct_log_upper_of_prime_error (by linarith : 1 < z)
    (abs_le.mp (reciprocal_error hzbig)).1
  have harg : -Real.eulerMascheroniConstant+(665701/1000000)/Real.log (z-1)+1/(z-1)
      ≤ -(57292358/100000000:ℝ) := by
    linarith only [er,e1,Pass103.gamma_tight.1]
  have expb : Real.exp (-(57292358/100000000:ℝ)) ≤ 5638745/10000000 := by
    rw [Real.exp_neg,←one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(57292358/100000000:ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  exact hM.trans ((Real.exp_le_exp.mpr harg).trans expb)

/-- The strict and inclusive products satisfy the manuscript's upper constant
above exp(155.1)+1. The intervening global product range is still open. -/
theorem upper_both_after_exp1551 {z : ℝ} (hz : Real.exp (1551/10)+1 ≤ z) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
    sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hzbig : 40000 ≤ z := by
    have h := Real.sum_le_exp_of_nonneg (x:=(1551/10:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [hz,h]
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    exact_mod_cast hzbig.trans (Nat.le_ceil z))).2
  have hv := (sieveV_log_sq_enclosure (by linarith : 3 < z) (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith)))
    (mertens_upper_after_exp1551 hz) _ (le_refl ⌈z⌉₊)).2
  have H : sieveV z*(Real.log z)^2 ≤ 2518824/1000000 := by
    linarith only [hv,hr]
  exact ⟨H,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans H⟩

end
end TwinJacobsthal.Pass121
