import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Dirichlet kernel peak bound: `|1 + 2 ∑_{k=1}^N cos(k*θ)| ≤ C * (2*N + 1)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (θ : ℝ),
    |1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ)| ≤ C * (2 * (N : ℝ) + 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro N θ
  let s := ∑ k ∈ Finset.Icc 1 N, Real.cos ((k:ℝ)*θ)
  have hs : |s| ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 N, |Real.cos ((k:ℝ)*θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1:ℝ) := Finset.sum_le_sum fun k _ => Real.abs_cos_le_one _
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  change |1+2*s| ≤ _
  have h := abs_add_le (1:ℝ) (2*s)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_one] at h
  linarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
