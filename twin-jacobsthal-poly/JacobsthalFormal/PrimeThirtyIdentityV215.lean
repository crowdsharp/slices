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

theorem primeThirtyFactorial_nonneg (n : ℕ) : 0≤primeThirtyFactorial n := by
  rw [primeThirtyFactorial_identity]
  apply Finset.sum_nonneg
  intro d hd
  exact mul_nonneg (by exact_mod_cast (primeThirtyFloor_bounds (n/d)).1) ArithmeticFunction.vonMangoldt_nonneg

theorem primeThirtyFactorial_le_psi (n : ℕ) : primeThirtyFactorial n≤primePsiNat n := by
  rw [primeThirtyFactorial_identity]
  apply Finset.sum_le_sum
  intro d hd
  have h : (primeThirtyFloor (n/d):ℝ)≤1 := by exact_mod_cast (primeThirtyFloor_bounds (n/d)).2
  simpa using mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))

theorem primeThirtyFloor_div_one {n d : ℕ} (hd : n/6<d) (hdn : d≤n) :
    primeThirtyFloor (n/d)=1 := by
  have hd0 : 0<d := by omega
  apply primeThirtyFloor_one
  · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdn)
  · apply (Nat.div_lt_iff_lt_mul hd0).mpr
    omega

theorem primePsiNat_sixth_recurrence (n : ℕ) :
    primePsiNat n≤primeThirtyFactorial n+primePsiNat (n/6) := by
  have hf : (Finset.range (n+1)).filter (fun d => d≤n/6)=Finset.range (n/6+1) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_range]
    have := Nat.div_le_self n 6
    omega
  have he : primePsiNat (n/6)=∑ d ∈ Finset.range (n+1),
      if d≤n/6 then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [← Finset.sum_filter,hf]
    rfl
  rw [primeThirtyFactorial_identity,he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hsmall : d≤n/6
  · rw [if_pos hsmall]
    have h : 0≤(primeThirtyFloor (n/d):ℝ)*ArithmeticFunction.vonMangoldt d :=
      mul_nonneg (by exact_mod_cast (primeThirtyFloor_bounds (n/d)).1) ArithmeticFunction.vonMangoldt_nonneg
    linarith
  · rw [if_neg hsmall,primeThirtyFloor_div_one (by omega) (by have := Finset.mem_range.mp hd; omega)]
    simp

/-- An exact two-sided comparison, with no asymptotic or distributional assumption. -/
theorem primeThirtyFactorial_sandwich (n : ℕ) :
    primePsiNat n-primePsiNat (n/6)≤primeThirtyFactorial n ∧ primeThirtyFactorial n≤primePsiNat n :=
  ⟨by have := primePsiNat_sixth_recurrence n; linarith,primeThirtyFactorial_le_psi n⟩

end
end JacobsthalFormal
