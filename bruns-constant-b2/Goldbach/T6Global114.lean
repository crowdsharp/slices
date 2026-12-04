import Goldbach.T6Cover114

namespace Goldbach.CubicJ0Tail
open TwinJacobsthal
noncomputable section

theorem T6_log_error_small_two {x : ℝ} (hx : 1≤x) (hu : x<1024) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  let n : ℕ := ⌊x⌋₊
  have hn : 1≤n := (Nat.le_floor_iff (show 0≤x by linarith)).mpr (by simpa using hx)
  have hnx : (n:ℝ)≤x := Nat.floor_le (by linarith)
  have hxn : x<(n:ℝ)+1 := Nat.lt_floor_add_one x
  have hnN : n<1024 := by exact_mod_cast (hnx.trans_lt hu)
  obtain ⟨c,hc,ha,hb⟩ := cells_cover n (Finset.mem_range.mpr hnN) hn
  apply T6ErrorCell_sound (cells_checked c hc)
  · exact (show (c.1:ℝ)≤n by exact_mod_cast ha).trans hnx
  · exact hxn.le.trans (by exact_mod_cast hb)

theorem T6_log_error_two {x : ℝ} (hx : 1≤x) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  by_cases h : x<1024
  · exact T6_log_error_small_two hx h
  · exact T6_log_error_large_two (le_of_not_gt h)

/-- The omitted tail of the convolution is controlled using the same constant. -/
theorem T6_log_error_below_one {x : ℝ} (hx : 0<x) (h1 : x≤1) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  have hz : T6 x=0 := contourSum_eq_zero_of_le_one _ h1
  have hlog : Real.log x≤0 := Real.log_nonpos hx.le h1
  have hg := sixWheelEulerConstant_enclosure_pass34
  have hc := T6EulerConstant_enclosure
  have he := Real.quadratic_le_exp_of_nonneg (show 0≤-Real.log x/4 by linarith)
  have hr : x^(-(1/4:ℝ))=Real.exp (-Real.log x/4) := by
    rw [Real.rpow_def_of_pos hx]; congr 1; ring
  rw [hr]
  have he1 : 1≤Real.exp (-Real.log x/4) := Real.one_le_exp (by linarith)
  have hgl : (2*sixWheelEulerConstant/3)*Real.log x≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog
  have hgu : (2*(60655647/100000000:ℝ)/3)*Real.log x≤
      (2*sixWheelEulerConstant/3)*Real.log x :=
    mul_le_mul_of_nonpos_right (by linarith) hlog
  rw [hz,zero_sub,sub_eq_add_neg,← neg_add,abs_neg,abs_le]
  unfold T6LogPolynomial
  constructor
  · nlinarith [sq_nonneg (Real.log x+4)]
  · nlinarith [sq_nonneg (Real.log x)]

/-- Uniform positive-domain core estimate for the full G2 convolution. -/
theorem T6_log_error_positive_two {x : ℝ} (hx : 0<x) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  by_cases h : 1≤x
  · exact T6_log_error_two h
  · exact T6_log_error_below_one hx (le_of_not_ge h)

end
end Goldbach.CubicJ0Tail
