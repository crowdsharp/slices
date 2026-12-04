import TwinJacobsthal.Pass212VTail

namespace TwinJacobsthal.Stage1

open Pass100Replay Pass212
noncomputable section

/-- Keep the height parameter in the existing smooth prime-log estimate.
The reciprocal error can then be charged at the individual Abel endpoint. -/
theorem reciprocal_error_at_height {H z : ℝ} (hH : 21 ≤ H) (hz : Real.exp H ≤ z) :
    |primeReciprocalError z| ≤ (84401/10^6)/(H-1) := by
  have hE : Real.exp (H-1) ≤ z-1 := by
    have h1 : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (H-1)).le
    rw [← Real.exp_add, sub_add_cancel] at hm
    linarith only [hm,hz,Real.add_one_le_exp (H-1),hH]
  have hCut : Real.exp (199/10) ≤ z-1 :=
    (Real.exp_le_exp.mpr (by linarith only [hH])).trans hE
  have hbig : (400000000:ℝ) ≤ z-1 := exp199div10_large.trans hCut
  have hz3 : (3:ℝ) ≤ z := by linarith only [hbig]
  have hzceil : 3 ≤ ⌈z⌉₊ := by exact_mod_cast hz3.trans (Nat.le_ceil z)
  let N := ⌈z⌉₊-3+2
  have hN : N+1 = ⌈z⌉₊ := by dsimp only [N]; omega
  have hq : z-1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil z
    rw [←hN, Nat.cast_add, Nat.cast_one] at h
    linarith only [h]
  have hlarge := hbig.trans hq
  have hnlog : H-1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith only [hlarge])).mpr (hE.trans hq)
  have herror := primeReciprocalError_ceil_of_log_bounds
    (a:=(-137669/100000:ℝ)) (b:=(-129229/100000:ℝ)) hz3
    (fun j hj => prime_log_error_after_exp199div10 (hCut.trans (hq.trans (by exact_mod_cast hj))))
  change _ ≤ ((-129229/100000:ℝ)-(-137669/100000:ℝ)+1/(N:ℝ))/Real.log N at herror
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<400000000) hlarge
  have hnum : (-129229/100000:ℝ)-(-137669/100000)+1/(N:ℝ) ≤ 84401/10^6 := by
    linarith only [hInv]
  exact herror.trans ((div_le_div_of_nonneg_right hnum (by linarith only [hnlog,hH])).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hH]) hnlog))

end
end TwinJacobsthal.Stage1
