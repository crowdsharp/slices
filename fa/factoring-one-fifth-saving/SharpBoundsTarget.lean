import Mathlib

namespace SharpBounds

/-- Stride-traded exponent-1/5 deterministic factoring sub-log saving c₁' ≤ (3/50) log(W/φ(W)) on admissible wheels. -/
def FactoringOneFifthSaving (c1_prime : ℝ) : Prop :=
  0 < c1_prime ∧ ∃ (p : ℕ), Nat.Prime p ∧ p ≤ 7 ∧
    c1_prime ≤ (3 / 50 : ℝ) * Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ))

end SharpBounds
namespace SharpBounds
theorem stride_log_bound :
    (17260924347106 / 1000000000000000 : ℝ) ≤ 3 / 50 * Real.log (4 / 3) := by
  have h := Real.sum_range_le_log_div (x := (1/7 : ℝ)) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : FactoringOneFifthSaving (20794415416797 / 500000000000000) := by
  refine ⟨by norm_num, 2, Nat.prime_two, by decide, ?_⟩
  have h := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  have he := Real.log_mul (by norm_num : (4 / 3 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)
  norm_num at he ⊢
  linarith only [he,h,stride_log_bound]
end SharpBounds
#print axioms SharpBounds.target_bound
