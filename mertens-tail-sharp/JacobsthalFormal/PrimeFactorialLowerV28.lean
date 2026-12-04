import JacobsthalFormal.PrimeWeightedSumV28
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

/-- The full geometric tail in Legendre's formula bounds every factorial
prime exponent, uniformly in the endpoint. -/
theorem prime_factorization_factorial_le_div_pred {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.factorial n).factorization p ≤ n/(p-1) := by
  have hd := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr
    (le_refl ((Nat.factorial n).factorization p))
  have hs := (hp.pow_dvd_factorial_iff (b:=Nat.log p n+1) (by omega)).mp hd
  exact hs.trans (Nat.geom_sum_Ico_le hp.two_le n (Nat.log p n+1))

theorem factorial_prime_support (n : ℕ) : (Nat.factorial n).factorization.support =
    (Finset.range (n+1)).filter Nat.Prime := by
  ext p
  simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hp,hpd,_⟩
    exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
  · rintro ⟨hpn,hp⟩
    exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩

/-- All prime powers in the factorial are accounted for by 1/(p-1). -/
theorem log_factorial_le_prime_geometric_sum (n : ℕ) :
    Real.log (Nat.factorial n:ℝ) ≤
      (n:ℝ)*(∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,factorial_prime_support,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hp1 : 1 ≤ p := hprime.one_lt.le
  have hp0 : (0:ℝ) < (p:ℝ)-1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    linarith
  have hv : ((Nat.factorial n).factorization p:ℝ) ≤ (n:ℝ)/((p:ℝ)-1) := by
    have hnat := prime_factorization_factorial_le_div_pred hprime n
    have hd : (n/(p-1))*(p-1) ≤ n := Nat.div_mul_le_self n (p-1)
    apply (le_div_iff₀ hp0).mpr
    have hh : (Nat.factorial n).factorization p*(p-1) ≤ n :=
      (Nat.mul_le_mul_right (p-1) hnat).trans hd
    exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp1))
  convert hm using 1 <;> ring
end
end JacobsthalFormal
