import Subcubic.SelbergTransform

/-! Completion of squares proves the exact minimum and its unique weights. -/
namespace Subcubic
open scoped BigOperators

theorem oddSelbergQuadratic_diagonal_y {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ) :
    oddSelbergQuadratic W w =
      ∑ m ∈ oddRadicals W, (oddSelbergY W w m)^2/(m.totient:ℝ) := by
  rw [oddSelbergQuadratic_diagonal hW]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm0,_,_,hms⟩ := (mem_oddRadicals hW).mp hm
  have ht : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
  unfold oddSelbergY
  rw [mul_pow,mul_pow,selberg_moebius_sq hms,one_mul]
  field_simp only [ht]
  <;> ring

theorem oddSelbergQuadratic_square_identity {W : ℝ} (hW : 1 ≤ W)
    (w : ℕ → ℝ) (c : ℝ) :
    (∑ m ∈ oddRadicals W, (oddSelbergY W w m-c)^2/(m.totient:ℝ)) =
      oddSelbergQuadratic W w-2*c*w 1+c^2*oddSelbergDenominator W := by
  rw [oddSelbergQuadratic_diagonal_y (by linarith),
    ← oddSelbergY_normalization hW w,oddSelbergDenominator_eq_sum]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [div_eq_mul_inv]
  ring

theorem oddSelbergQuadratic_variance {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) :
    oddSelbergQuadratic W w = 1/oddSelbergDenominator W +
      ∑ m ∈ oddRadicals W, (oddSelbergY W w m-1/oddSelbergDenominator W)^2/(m.totient:ℝ) := by
  have hJ : oddSelbergDenominator W ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (oddSelbergDenominator_one_le hW))
  rw [oddSelbergQuadratic_square_identity hW w,hw]
  field_simp only [hJ]
  <;> ring

theorem oddSelbergQuadratic_lower_bound {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) : 1/oddSelbergDenominator W ≤ oddSelbergQuadratic W w := by
  rw [oddSelbergQuadratic_variance hW hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun m _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))

theorem oddSelbergWeight_quadratic {W : ℝ} (hW : 1 ≤ W) :
    oddSelbergQuadratic W (oddSelbergWeight W) = 1/oddSelbergDenominator W := by
  rw [oddSelbergQuadratic_variance hW (oddSelbergWeight_one hW)]
  have hz : (∑ m ∈ oddRadicals W,
      (oddSelbergY W (oddSelbergWeight W) m-1/oddSelbergDenominator W)^2/(m.totient:ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [oddSelbergY_optimal_value hW hm]
    simp
  rw [hz,add_zero]

theorem oddSelbergQuadratic_eq_min_iff_y {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) :
    oddSelbergQuadratic W w = 1/oddSelbergDenominator W ↔
      ∀ m ∈ oddRadicals W, oddSelbergY W w m = 1/oddSelbergDenominator W := by
  rw [oddSelbergQuadratic_variance hW hw]
  have he : ∀ a b : ℝ, a+b=a ↔ b=0 := by intros; constructor <;> intro h <;> linarith
  rw [he]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun m _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  apply forall_congr'
  intro m
  apply imp_congr_right
  intro hm
  have hm0 := ((mem_oddRadicals (by linarith : 0 ≤ W)).mp hm).1
  have ht : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
  simp [div_eq_zero_iff,ht,sq_eq_zero_iff,sub_eq_zero]

theorem oddSelbergWeight_unique_on_support {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) (hmin : oddSelbergQuadratic W w = 1/oddSelbergDenominator W) :
    ∀ d ∈ oddRadicals W, w d = oddSelbergWeight W d := by
  apply oddSelbergTransform_injective (by linarith)
  intro m hm
  obtain ⟨hm0,_,_,hms⟩ := (mem_oddRadicals (by linarith : 0 ≤ W)).mp hm
  have ht : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
  have hmu : (ArithmeticFunction.moebius m:ℝ) ≠ 0 := by
    have h := selberg_moebius_sq hms
    intro hz
    rw [hz] at h
    norm_num at h
  have hy := (oddSelbergQuadratic_eq_min_iff_y hW hw).mp hmin m hm
  rw [← oddSelbergY_optimal_value hW hm] at hy
  exact mul_left_cancel₀ (mul_ne_zero hmu ht) hy

theorem oddSelbergWeight_minimizes {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) :
    oddSelbergQuadratic W (oddSelbergWeight W) ≤ oddSelbergQuadratic W w := by
  rw [oddSelbergWeight_quadratic hW]
  exact oddSelbergQuadratic_lower_bound hW hw

theorem oddSelbergWeight_unique {W : ℝ} (hW : 1 ≤ W) {w : ℕ → ℝ}
    (hw : w 1 = 1) (hsupport : ∀ d ∉ oddRadicals W, w d = 0)
    (hmin : oddSelbergQuadratic W w = 1/oddSelbergDenominator W) :
    w = oddSelbergWeight W := by
  funext d
  by_cases hd : d ∈ oddRadicals W
  · exact oddSelbergWeight_unique_on_support hW hw hmin d hd
  · rw [hsupport d hd,oddSelbergWeight_eq_zero_of_not_mem (by linarith) hd]

end Subcubic
