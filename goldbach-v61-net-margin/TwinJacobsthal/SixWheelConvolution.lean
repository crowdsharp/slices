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

theorem D6_wheel_convolution (x : ℝ) :
    D6 x=∑ n∈contourBelow x,wheelUnit n*wheelCount (x/(n:ℝ)) := by
  rw [D6,← wheelUnit_square,contourSum_convolution]
  rfl

theorem T6_wheel_convolution (x : ℝ) :
    T6 x=∑ n∈contourBelow x,wheelReciprocal n*wheelHarmonic (x/(n:ℝ)) := by
  rw [T6,← wheelReciprocal_square,contourSum_convolution]
  rfl

theorem D6_wheel_count_sum (x : ℝ) :
    D6 x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),wheelCount (x/(n:ℝ)) := by
  rw [D6_wheel_convolution,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [wheelUnit_apply]
  split_ifs <;> simp

theorem T6_wheel_harmonic_sum (x : ℝ) :
    T6 x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),
      (n:ℝ)⁻¹*wheelHarmonic (x/(n:ℝ)) := by
  rw [T6_wheel_convolution,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [wheelReciprocal_apply]
  split_ifs <;> simp

theorem wheelHarmonic_nonneg (x : ℝ) : 0≤wheelHarmonic x := by
  rw [wheelHarmonic_eq_sum]
  exact Finset.sum_nonneg (fun n _ => by positivity)

end
end TwinJacobsthal
