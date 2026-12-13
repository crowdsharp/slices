import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-totient-farey-density-n23` — Multiplicative Number Theory · Totient & Farey Density):
    Summatory Euler Totient & Farey-Sequence Visibility Density Φ(23)/23².
    Exact normalized summatory totient constant Φ(23)/23² = 172/529 = 172/529 (converging to 3/π² ≈ 0.30396), strictly improving the Cauchy–Schwarz divisor-totient floor (∑ n)²/(N² ∑ n·d(n)) = 36/251. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C * ((23 : ℝ) ^ 2) ≤ (∑ n ∈ Finset.Icc 1 23, (Nat.totient n : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (172/529 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hNat : (∑ j ∈ Finset.Icc (1 : ℕ) 23, Nat.totient j) = 172 := by decide +kernel
  have hReal : (∑ j ∈ Finset.Icc (1 : ℕ) 23, (Nat.totient j : ℝ)) = 172 := by
    exact_mod_cast hNat
  rw [hReal]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
