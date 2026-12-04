import TwinBrunSieve.DivisorLargeAlgebra

namespace TwinBrunSieve
set_option maxHeartbeats 2000000

/-- The harmonic sum on the hyperbola is bounded in terms of the split. -/
theorem weightedHarmonicError_split_bound {x : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hx : (M : ℝ)^2 ≤ x) :
    |weightedHarmonicError x M| ≤ (M : ℝ)⁻¹/2+((M : ℝ)⁻¹)^2/12 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hm0) hx
  have hmx : (M : ℝ) ≤ x := by nlinarith
  have h := weightedHarmonicError_abs hx0 hmx
  have hxx : (M : ℝ)^4 ≤ x^2 := by nlinarith [sq_le_sq₀ (sq_nonneg (M : ℝ)) hx0.le |>.mpr hx]
  have h1 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ M by positivity)
    (show 0 < 2*(M : ℝ)^2 by positivity) (show 2*(M : ℝ)^2 ≤ 2*x by linarith)
  have h2 := div_le_div_of_nonneg_left (show 0 ≤ (M : ℝ)*((M : ℝ)+1) by positivity)
    (show 0 < 24*(M : ℝ)^4 by positivity) (show 24*(M : ℝ)^4 ≤ 24*x^2 by linarith)
  have he : (M : ℝ)/(2*(M : ℝ)^2)+(M : ℝ)*((M : ℝ)+1)/(24*(M : ℝ)^4) =
      (M : ℝ)⁻¹/2+(((M : ℝ)⁻¹)^2+((M : ℝ)⁻¹)^3)/24 := by
    field_simp
    <;> ring
  have ht0 : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hm0.le
  have ht1 : (M : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hm0).mpr hm
  have hp := pow_le_pow_of_le_one ht0 ht1 (by decide : 2 ≤ 3)
  have hh := h.trans (add_le_add h1 h2)
  rw [he] at hh
  linarith

/-- The limit remainder is at most one twelfth of the squared inverse split. -/
theorem stieltjes_error_split_bound {M : ℕ} (hM : 8 ≤ M) :
    |stieltjesCenter M-firstStieltjesConstant| ≤ ((M : ℝ)⁻¹)^2/12 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hm0 : (0 : ℝ) < M := by linarith
  have hl : Real.log (M : ℝ)+1 ≤ M := by linarith [Real.log_le_sub_one_of_pos hm0]
  have hr := firstStieltjesConstant_error hM
  have hb := div_le_div_of_nonneg_right hl (show 0 ≤ 12*(M : ℝ)^4 by positivity)
  have he : (M : ℝ)/(12*(M : ℝ)^4) = ((M : ℝ)⁻¹)^3/12 := by
    field_simp
    <;> ring
  unfold stieltjesRadius at hr
  have hh := hr.trans hb
  rw [he] at hh
  have hp := pow_le_pow_of_le_one (inv_nonneg.mpr hm0.le)
    ((inv_le_one₀ hm0).mpr hm) (by decide : 2 ≤ 3)
  linarith

/-- The positive accelerated harmonic correction has a small weighted bound. -/
theorem harmonicSecondError_weighted_bound {M : ℕ} {d : ℝ}
    (hM : 1 ≤ M) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ 2*(Real.log M+d)*harmonicSecondError M ∧
      2*(Real.log M+d)*harmonicSecondError M ≤ ((M : ℝ)⁻¹)^2/60 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hz0 : 0 ≤ Real.log M+d := add_nonneg (Real.log_nonneg hm) hd0
  have hzM : Real.log M+d ≤ M := by linarith [Real.log_le_sub_one_of_pos hm0]
  have heps := harmonicSecondError_bounds hM
  have hb := mul_le_mul hzM heps.2 heps.1 hm0.le
  have he : (M : ℝ)*(1/(120*(M : ℝ)^4)) = ((M : ℝ)⁻¹)^3/120 := by
    field_simp
    <;> ring
  rw [he] at hb
  have hp := pow_le_pow_of_le_one (inv_nonneg.mpr hm0.le)
    ((inv_le_one₀ hm0).mpr hm) (by decide : 2 ≤ 3)
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hz0) heps.1
  · nlinarith

/-- The integer harmonic discrepancy is between zero and 1/(2M). -/
theorem harmonic_integer_error_nonneg_upper {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ (harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant ∧
      (harmonic M : ℝ)-Real.log M-Real.eulerMascheroniConstant ≤ (M : ℝ)⁻¹/2 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have ht0 : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hm0.le
  have ht1 : (M : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hm0).mpr hm
  have hsq : ((M : ℝ)⁻¹)^2 ≤ (M : ℝ)⁻¹ := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hl := (harmonic_integer_accelerated hM).1
  have hu := harmonic_integer_upper hM
  simp only [div_eq_mul_inv,mul_inv_rev] at hu ⊢
  constructor <;> nlinarith

/-- A uniform inverse-split estimate, with all analytic terms discharged. -/
theorem divisor_error_large_split {x : ℝ} {M : ℕ} (hM : 8 ≤ M)
    (hx : 0 < x) (hlo : M*M ≤ ⌊x⌋₊) (hhi : ⌊x⌋₊ < (M+1)*(M+1)) :
    |divisorLogError (2*Real.eulerMascheroniConstant)
      (Real.eulerMascheroniConstant^2-2*firstStieltjesConstant) x| ≤
        (M : ℝ)⁻¹+((M : ℝ)⁻¹)^2 := by
  have hm : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hloR : (M : ℝ)^2 ≤ x := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hlo
    push_cast at h
    nlinarith [Nat.floor_le hx.le]
  have hhiR : x ≤ ((M : ℝ)+1)^2 := by
    have h := (Nat.floor_lt hx.le).mp hhi
    push_cast at h
    nlinarith
  have hd := log_square_gap hm0 hloR hhiR
  change 0 ≤ hyperbolaLogGap x M ∧ hyperbolaLogGap x M ≤ 2/(M : ℝ) at hd
  have ht : (M : ℝ)⁻¹ ≤ 1/8 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<8) hm
  have hd1 : hyperbolaLogGap x M ≤ 1 := by
    simp only [div_eq_mul_inv] at hd
    linarith
  have hh := harmonic_integer_error_nonneg_upper (show 1 ≤ M by omega)
  have he := harmonicSecondError_weighted_bound (show 1 ≤ M by omega) hd.1 hd1
  have hr := stieltjes_error_split_bound hM
  have hw := weightedHarmonicError_split_bound (show 1 ≤ M by omega) hloR
  have hb := divisor_cancelled_algebra_bound (t:=(M : ℝ)⁻¹)
    (d:=hyperbolaLogGap x M) (inv_nonneg.mpr hm0.le) hd.1
    (by simpa [div_eq_mul_inv] using hd.2) hd1 hh.1 hh.2 he.1 he.2 hr hw
  rw [divisor_error_cancelled_expansion hx hlo hhi]
  simpa only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_assoc] using hb

end TwinBrunSieve
