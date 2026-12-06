import JacobsthalFormal.PrimeFactorialUpperV216
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def primePsiNat (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

theorem primePsiNat_nonneg (n : ℕ) : 0≤primePsiNat n :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem primeThetaNat_le_primePsiNat (n : ℕ) : primeThetaNat n≤primePsiNat n := by
  unfold primeThetaNat primePsiNat
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hp : d.Prime
  · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp,ite_false]
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem factorial_log_sum_range (n : ℕ) :
    Real.log (n.factorial:ℝ)=∑ i ∈ Finset.range n, Real.log ((i+1:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Finset.sum_range_succ,ih]
    ring

theorem divisors_filter_big_range {i n : ℕ} (hi : i<n) :
    (Finset.range (n+1)).filter (fun d => d∣i+1)=(i+1).divisors := by
  ext d
  simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
  constructor
  · intro h
    exact ⟨h.2,by omega⟩
  · intro h
    have := Nat.le_of_dvd (show 0 < i+1 by omega) h.1
    exact ⟨by omega,h.1⟩

/-- Legendre's factorial identity expressed as a sum over prime powers. -/
theorem primePsi_factorial_identity (n : ℕ) :
    Real.log (n.factorial:ℝ)=
      ∑ d ∈ Finset.range (n+1), ((n/d:ℕ):ℝ)*ArithmeticFunction.vonMangoldt d := by
  calc
    _=∑ i ∈ Finset.range n, ∑ d ∈ (i+1).divisors, ArithmeticFunction.vonMangoldt d := by
      rw [factorial_log_sum_range]
      simp only [ArithmeticFunction.vonMangoldt_sum]
    _=∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n+1),
        if d∣i+1 then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← divisors_filter_big_range (Finset.mem_range.mp hi),Finset.sum_filter]
    _=∑ d ∈ Finset.range (n+1), ∑ i ∈ Finset.range n,
        if d∣i+1 then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples]
      simp only [nsmul_eq_mul]

theorem primePsi_factorial_extended {n N : ℕ} (hn : n≤N) :
    Real.log (n.factorial:ℝ)=
      ∑ d ∈ Finset.range (N+1), ((n/d:ℕ):ℝ)*ArithmeticFunction.vonMangoldt d := by
  rw [primePsi_factorial_identity]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro d hd hdn
  have hnd : n<d := by simp only [Finset.mem_range] at hdn; omega
  rw [Nat.div_eq_of_lt hnd]
  simp

end
end JacobsthalFormal
