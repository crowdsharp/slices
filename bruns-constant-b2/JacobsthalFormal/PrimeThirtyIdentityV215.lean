import JacobsthalFormal.PrimePsiFactorialV215
import JacobsthalFormal.PrimeThirtyFloorV215

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def primeThirtyFactorial (n : ℕ) : ℝ :=
  Real.log (n.factorial:ℝ)+Real.log ((n/30).factorial:ℝ)-
    Real.log ((n/2).factorial:ℝ)-Real.log ((n/3).factorial:ℝ)-Real.log ((n/5).factorial:ℝ)

theorem primeThirtyFactorial_identity (n : ℕ) :
    primeThirtyFactorial n=∑ d ∈ Finset.range (n+1),
      (primeThirtyFloor (n/d):ℝ)*ArithmeticFunction.vonMangoldt d := by
  unfold primeThirtyFactorial
  rw [primePsi_factorial_identity,
    primePsi_factorial_extended (Nat.div_le_self n 30),
    primePsi_factorial_extended (Nat.div_le_self n 2),
    primePsi_factorial_extended (Nat.div_le_self n 3),
    primePsi_factorial_extended (Nat.div_le_self n 5)]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv (k : ℕ) : n/k/d=n/d/k := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm k d]
  simp only [hdiv,primeThirtyFloor,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  ring

theorem primeThirtyFactorial_le_psi (n : ℕ) : primeThirtyFactorial n≤primePsiNat n := by
  rw [primeThirtyFactorial_identity]
  apply Finset.sum_le_sum
  intro d hd
  have h : (primeThirtyFloor (n/d):ℝ)≤1 := by exact_mod_cast (primeThirtyFloor_bounds (n/d)).2
  simpa using mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))

end
end JacobsthalFormal
