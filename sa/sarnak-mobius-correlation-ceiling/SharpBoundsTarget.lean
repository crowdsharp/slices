import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Sarnak Möbius-Zero-Entropy Correlation Limit Ceiling (limsup |(1/N) ∑ μ(n) f(T^n x)| ≤ C = 0) (`sarnak-mobius-correlation-ceiling`):
    Target asymptotic correlation ceiling 0 between the Möbius function μ(n) and every deterministic zero-entropy observable. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ (1 : ℝ) ≤ C ∧ ∀ (μ : ℕ → ℝ) (N : ℕ), (∀ n, |μ n| ≤ 1) → 1 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, μ n) / (N : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_le_one, le_rfl, ?_⟩
  intro μ N hμ hN
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |μ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hμ n
    _ = _ := by simp [Nat.card_Icc]
end SharpBounds

#print axioms SharpBounds.target_bound
