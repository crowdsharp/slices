import TwinJacobsthal.SixWheelHyperbola

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- At an integer cutoff, n=N is excluded and the zero coefficient contributes nothing. -/
theorem contourSum_nat (f : ArithmeticFunction ℝ) (N : ℕ) :
    contourSum f (N:ℝ)=∑ n∈Finset.range N,f n := by
  simp only [contourSum,contourBelow,Nat.ceil_natCast,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · rw [if_pos (Nat.pos_of_ne_zero hn)]

theorem contourSum_nat_succ (f : ArithmeticFunction ℝ) (N : ℕ) :
    contourSum f ((N+1:ℕ):ℝ)=contourSum f (N:ℝ)+f N := by
  rw [contourSum_nat,contourSum_nat,Finset.sum_range_succ]

theorem D6_nat_succ (N : ℕ) : D6 ((N+1:ℕ):ℝ)=D6 (N:ℝ)+d6Arithmetic N :=
  contourSum_nat_succ _ _

theorem T6_nat_succ (N : ℕ) : T6 ((N+1:ℕ):ℝ)=T6 (N:ℝ)+t6Arithmetic N :=
  contourSum_nat_succ _ _

theorem wheelCount_boundary_values :
    wheelCount 0=0 ∧ wheelCount 1=0 ∧ wheelCount 5=1 ∧ wheelCount 6=2 ∧
      wheelCount 7=2 ∧ wheelCount 8=3 := by
  norm_num [wheelCount_eq_nat,wheelCountNat_formula]

theorem wheelCount_error_at_five : |wheelCount 5-5/3|=(2/3:ℝ) := by
  norm_num [wheelCount_eq_nat,wheelCountNat_formula]

/-- The uniform 2/3 discrepancy constant cannot be decreased. -/
theorem wheelCount_error_constant_optimal (C : ℝ)
    (h : ∀ x : ℝ,0≤x → |wheelCount x-x/3|≤C) : (2/3:ℝ)≤C := by
  have he := h 5 (by norm_num)
  rwa [wheelCount_error_at_five] at he

/-- Perfect-square cutoff: the diagonal 5*5 is still excluded at x=25. -/
theorem D6_twenty_five : D6 25=15 := by
  have h := D6_hyperbola (x:=25) (r:=5) (by norm_num) (by norm_num) (by norm_num)
  have hset : (contourBelow 5).filter (fun n => n.Coprime 6)={1} := by
    have hc : ⌈(5:ℝ)⌉₊=5 := by norm_num
    rw [contourBelow,hc]
    decide +kernel
  rw [hset] at h
  simp only [Finset.sum_singleton,Nat.cast_one,div_one] at h
  norm_num [wheelCount_eq_nat,wheelCountNat_formula] at h
  exact h

/-- Crossing 25 adds tau(25)=3 to D6 and tau(25)/25 to T6. -/
theorem divisor_summatory_jump_at_twenty_five :
    D6 26=D6 25+3 ∧ T6 26=T6 25+3/25 := by
  have hd : d6Arithmetic (5^2)=3 := by
    rw [d6Arithmetic,restrictSix_apply,if_pos (by decide : Nat.Coprime (5^2) 6),
      natCoe_apply,sigma_zero_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num
  have ht : t6Arithmetic (5^2)=3/25 := by
    rw [t6Arithmetic,restrictSix_apply,if_pos (by decide : Nat.Coprime (5^2) 6),
      arithmeticTwist_apply,reciprocalWeight,natCoe_apply,
      sigma_zero_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num
  norm_num at hd ht
  constructor
  · simpa only [show 25+1=26 by decide,Nat.cast_ofNat,hd] using D6_nat_succ 25
  · simpa only [show 25+1=26 by decide,Nat.cast_ofNat,ht] using T6_nat_succ 25

theorem D6_twenty_six : D6 26=18 := by
  rw [divisor_summatory_jump_at_twenty_five.1,D6_twenty_five]
  norm_num

end
end TwinJacobsthal
