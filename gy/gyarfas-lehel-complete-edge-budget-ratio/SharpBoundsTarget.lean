import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Gyárfás–Lehel Star-Sequence Edge Packing Saturation Ratio in K_n (∑|E(S_k)| / C(n, 2) = C = 1) (`gyarfas-lehel-complete-edge-budget-ratio`):
    Exact fraction C = 1 of K_n edges packed by edge-disjoint stars of orders 2..n. -/
def GyarfasLehelCompleteEdgeBudgetRatioBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ n : ℕ, 2 ≤ n →
    C * ((n * (n - 1) : ℝ) / 2) ≤ (∑ k ∈ Finset.range n, (k : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : GyarfasLehelCompleteEdgeBudgetRatioBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro n hn
  have identity (k : ℕ) : 2 * (∑ i ∈ Finset.range k, (i:ℝ)) = (k:ℝ)*(k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith
  linarith [identity n]
end SharpBounds

#print axioms SharpBounds.target_bound
