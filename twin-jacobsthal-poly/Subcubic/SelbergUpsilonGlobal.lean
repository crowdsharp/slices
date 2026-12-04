import Subcubic.SelbergEulerMajorant
import Subcubic.UpsilonFiniteBounds

/-! The uniform numerical conclusion of Lemma 4.6, for every real W >= 9. -/
namespace Subcubic
open scoped BigOperators

theorem selbergFirstMoment_bound {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) ≤ (164014/100000:ℝ) :=
  (selbergFirstMoment_le_euler hW).trans selbergEulerOne_converges_and_bound.2

theorem selbergSqrtMoment_bound {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤ (310784/100000:ℝ) :=
  (selbergSqrtMoment_le_euler hW).trans selbergEulerSqrt_converges_and_bound.2

theorem oddSelbergUpsilon_le_explicit_moments {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W ≤ (4/9:ℝ)*W*(164014/100000) +
      (8/9:ℝ)*Real.sqrt W*(310784/100000) := by
  apply (oddSelbergUpsilon_le_sqrt_moments hW).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (selbergFirstMoment_bound hW) (by positivity)
  · exact mul_le_mul_of_nonneg_left (selbergSqrtMoment_bound hW) (by positivity)

theorem large_upsilon_079 {W : ℝ} (hW : 3721 ≤ W) :
    oddSelbergUpsilon W < (79/100:ℝ)*W := by
  have hW0 : 0 ≤ W := by linarith
  have hroot : (61:ℝ) ≤ Real.sqrt W :=
    (Real.le_sqrt (by norm_num) hW0).mpr (by norm_num; exact hW)
  have hsq := Real.sq_sqrt hW0
  have hm := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg W)
  have hu := oddSelbergUpsilon_le_explicit_moments hW0
  nlinarith

theorem oddSelbergUpsilon_lt_079 {W : ℝ} (hW : 9 ≤ W) :
    oddSelbergUpsilon W < (79/100:ℝ)*W := by
  by_cases hh : W ≤ 3722
  · exact finite_upsilon_079 hW hh
  · exact large_upsilon_079 (by linarith)

end Subcubic
