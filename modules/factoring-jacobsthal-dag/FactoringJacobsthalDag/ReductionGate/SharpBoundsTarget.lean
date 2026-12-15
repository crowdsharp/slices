import FactoringJacobsthalDag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FactoringJacobsthalDag.ReductionGate
open FactoringJacobsthalDag.Specs

theorem reduction_gate_ok : ReductionGateSpec := by
  intro shard₁ shard₂ shard₃ shard₄ shard₅ shard₆ tail sieve
  have allTheta (n : ℕ) : chebyshevThetaNat n ≤ (41 / 40 : ℝ) * (n : ℝ) := by
    by_cases h : 3594641 < n
    · exact tail.1 n h
    have hself : chebyshevThetaNat n ≤ (n : ℝ) := by
      by_cases h₁ : n ≤ 600000
      · exact shard₁ n (Nat.zero_le n) h₁
      by_cases h₂ : n ≤ 1200000
      · exact shard₂ n (by omega) h₂
      by_cases h₃ : n ≤ 1800000
      · exact shard₃ n (by omega) h₃
      by_cases h₄ : n ≤ 2400000
      · exact shard₄ n (by omega) h₄
      by_cases h₅ : n ≤ 3000000
      · exact shard₅ n (by omega) h₅
      · exact shard₆ n (by omega) (by omega)
    exact hself.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 41 / 40) (Nat.cast_nonneg n))
  refine ⟨allTheta, ?_⟩
  obtain ⟨C₀, h₀, hrad⟩ := tail.2 allTheta
  obtain ⟨C₁, h₁, hgap⟩ := sieve
  refine ⟨C₁ * C₀ ^ 2, mul_pos h₁ (pow_pos h₀ 2), ?_⟩
  intro m hm a
  obtain ⟨k, hk, hsize, hcop⟩ := hgap m hm a
  refine ⟨k, hk, hsize.trans ?_, hcop⟩
  have hnonneg : 0 ≤ (m.primeFactors.card : ℝ) * Real.log ((m.primeFactors.card : ℝ) + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      ((by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  calc
    _ ≤ C₁ * (C₀ * Real.log (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg (hrad m hm) 2) h₁.le
    _ = _ := by ring

#print axioms reduction_gate_ok
end FactoringJacobsthalDag.ReductionGate
