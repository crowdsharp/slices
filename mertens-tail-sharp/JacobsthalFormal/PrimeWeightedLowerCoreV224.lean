import JacobsthalFormal.PrimePowerCorrectionV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Separate the higher-power correction without discarding its sign. -/
theorem prime_geometric_sum_split (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) =
      (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ))+
        primePowerCorrection n := by
  rw [primePowerCorrection,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  field_simp [show (p:ℝ) ≠ 0 by linarith,show (p:ℝ)-1 ≠ 0 by linarith]
  <;> ring

/-- The matching lower estimate retains the exact factorial endpoint and
all higher-prime-power corrections. -/
theorem prime_weighted_sum_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-primePowerCorrection n ≤
      ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have hl := log_factorial_lower n hn
  have hu := log_factorial_le_prime_geometric_sum n
  rw [prime_geometric_sum_split] at hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn0).mp
  have he : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
  nlinarith

/-- Uniform lower weighted-prime estimate with a tunable finite correction. -/
theorem prime_weighted_sum_lower_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-
      (primePowerCorrection m+primePowerTailPotential m) ≤
        ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have h := prime_weighted_sum_lower n hn
  have hQ := primePowerCorrection_uniform hm n
  linarith

end
end JacobsthalFormal
