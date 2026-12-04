import JacobsthalFormal.PrimeFactorialLowerV28

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The upper elementary Stirling inequality saves one in the weighted
prime discrepancy, up to an explicit decaying endpoint term. -/
theorem log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hn0 hs)
    rw [Real.log_div hn0.ne' hs.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hs.le
    have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)-1) = -1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

/-- Elementary monotonicity of the factorial endpoint correction. -/
theorem prime_weighted_endpoint_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Real.log b+1)/b ≤ (Real.log a+1)/a := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl ha0.le
  have he : a*(b/a-1)=b-a := by field_simp <;> ring
  rw [he] at hm
  have hpos := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  apply (div_le_div_iff₀ hb0 ha0).mpr
  nlinarith

end
end JacobsthalFormal
