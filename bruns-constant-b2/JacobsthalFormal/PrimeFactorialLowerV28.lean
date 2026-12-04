import JacobsthalFormal.PrimeChebyshevV28

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The elementary lower Stirling inequality with its endpoint +1 retained. -/
theorem log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1 ≤ Real.log (Nat.factorial n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hs hn0)
    rw [Real.log_div hs.ne' hn0.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hn0.le
    have he : (n:ℝ)*(((n:ℝ)+1)/(n:ℝ)-1)=1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

end
end JacobsthalFormal
