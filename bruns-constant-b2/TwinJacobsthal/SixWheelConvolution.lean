import TwinJacobsthal.SixWheelCount

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

theorem arithmeticTwist_restrictSix (w : ℕ→ℝ) (f : ArithmeticFunction ℝ) :
    arithmeticTwist w (restrictSix f)=restrictSix (arithmeticTwist w f) := by
  ext n
  simp only [arithmeticTwist_apply,restrictSix_apply]
  split_ifs <;> simp

theorem wheelUnit_square : wheelUnit*wheelUnit=d6Arithmetic := by
  have h := contourLinearBase_square (fun _ => 1) (by intros; norm_num)
  simp only [contourLinearBase,arithmeticTwist_const_one] at h
  rw [wheelUnit,← restrictSix_mul,h]
  rfl

theorem wheelReciprocal_square : wheelReciprocal*wheelReciprocal=t6Arithmetic := by
  rw [wheelReciprocal,← arithmeticTwist_mul _ reciprocalWeight_mul,
    wheelUnit_square,d6Arithmetic,arithmeticTwist_restrictSix]
  rfl

end
end TwinJacobsthal
