import TwinJacobsthal.Pass103V

namespace TwinJacobsthal.Pass103
noncomputable section

theorem v_upper_6000 {z : ℝ} (hz : Real.exp 6000≤z) :
    sieveV z*(Real.log z)^2 ≤ 24981/10000 ∧ sieveVInclusive z*(Real.log z)^2 ≤ 24981/10000 := by
  have hh := Real.sum_le_exp_of_nonneg (x:=(6000:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hz0 : 1000000000 ≤ z-1 := by linarith
  have h2 : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have he := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 5999).le
  rw [← Real.exp_add] at he
  norm_num only at he
  have hp := Real.add_one_le_exp (5999:ℝ)
  have hlog : 5999 ≤ Real.log (z-1) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have ep := (abs_le.mp (Pass101.reciprocal_error (z:=z) (by linarith))).1
  have er := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤104/125) (by norm_num : (0:ℝ)<5999) hlog
  have hM := Pass100Replay.mertensProduct_log_upper_of_prime_error (by linarith : 1<z) ep
  have e1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000000000) hz0
  let e : ℝ := (104/125)/Real.log (z-1)+1/(z-1)
  have hη : 2*e ≤ 28/100000 := by dsimp [e]; linarith only [er,e1]
  have hexp := (Real.exp_le_exp.mpr hη).trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have exp2 : Real.exp (-Real.eulerMascheroniConstant+(104/125)/Real.log (z-1)+1/(z-1))^2 =
      Real.exp (-2*Real.eulerMascheroniConstant)*Real.exp (2*e) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp [e]; ring
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    have h := (show (40000:ℝ)≤z by linarith).trans (Nat.le_ceil z)
    exact_mod_cast h)).2
  have hv := (sieveV_log_sq_enclosure (by linarith : 3<z) (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith))) hM _ (le_refl ⌈z⌉₊)).2
  rw [exp2] at hv
  have he0 : Real.exp (-2*Real.eulerMascheroniConstant) ≤ 2*157618380221886/1000000000000000 := by linarith only [initial_coefficient.2]
  have hm := mul_le_mul he0 hexp (Real.exp_pos _).le (by norm_num)
  have h := mul_le_mul hr hm (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
  have U : sieveV z*(Real.log z)^2≤24981/10000 := by linarith only [hv,h]
  exact ⟨U,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans U⟩

end
end TwinJacobsthal.Pass103
