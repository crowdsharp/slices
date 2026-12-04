import V5MoebiusTheta
namespace JacobsthalFormal.V5Transfer
noncomputable section
theorem primeTheta_log_cube_CMoeb_small5 {x : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hx4 : x ≤ Real.exp 5) :
    |primeThetaSummatory x/x-1| ≤ CMoeb/(Real.log (x/2))^3 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : Real.log x ≤ 5 := by simpa using Real.log_le_log hx0 hx4
  have hL : 1 ≤ Real.log (x/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x/2 by linarith)
  have hL4 : Real.log (x/2) ≤ 5 := (Real.log_le_log (by positivity) (by linarith : x/2≤x)).trans hlx
  obtain ⟨hn,hu⟩ := primeThetaSummatory_nonneg_and_le hx1
  have hnorm0 : 0 ≤ primeThetaSummatory x/x := div_nonneg hn hx0.le
  have hnorm4 : primeThetaSummatory x/x ≤ 5 := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlx hx0.le]
  have hb : |primeThetaSummatory x/x-1| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := pow_le_pow_left₀ (show 0≤Real.log (x/2) by linarith) hL4 3
  have hC := CMoeb_ge_1280
  apply hb.trans
  apply (le_div_iff₀ (by positivity : 0 < (Real.log (x/2))^3)).mpr
  norm_num at hp
  linarith

theorem primeTheta_log_cube_CMoeb {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |primeThetaSummatory x/x-1| ≤ CMoeb/(Real.log (x/2))^3 := by
  by_cases hbig : 2*Real.exp 4 ≤ x
  · exact EnvelopeTransfer.primeThetaSummatory_log_cube_decay_sharp hbig
  · have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hb : 2*Real.exp 4 ≤ Real.exp 5 := by
      calc
        _ ≤ Real.exp 1*Real.exp 4 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 4).le
        _ = _ := by rw [←Real.exp_add];norm_num
    exact primeTheta_log_cube_CMoeb_small5 hx ((le_of_not_ge hbig).trans hb)

theorem weighted_CMoeb_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |mertensWeightedRemainder a-mertensWeightedConstant| ≤ 6*CMoeb/(Real.log a)^2 := by
  apply weighted_CMoeb_of_large_theta _ ha
  intro x hx
  have hb : 2*Real.exp 1≤Real.exp 4 := by
    have htwo : (2:ℝ)≤Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
    calc
      _ ≤ Real.exp 3*Real.exp 1 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 1).le
      _ = _ := by rw [←Real.exp_add];norm_num
  exact primeTheta_log_cube_CMoeb (hb.trans hx)

theorem harmonic_CMoeb_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*CMoeb/(Real.log a)^3 := by
  apply harmonic_CMoeb_of_weighted_square ha
  intro t ht
  exact weighted_CMoeb_unconditional (ha.trans ht)

end
end JacobsthalFormal.V5Transfer
