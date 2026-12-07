import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Steiner 1-Cycle Denominator Floor min_{2≤m≤25, 2^k>3^m} (2^k − 3^m) ≥ C (Exact 5 at 2⁵ − 3³ = 32 − 27) (`min_{2 <= m <= 25, 1 <= k <= 42, 2^k > 3^m} (2^k - 3^m) >= C  (1 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 1 42, 3 ^ m < 2 ^ k → C ≤ (((2 ^ k - 3 ^ m : ℕ) : ℝ))

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
theorem target_bound : target_pred 5 := by
  intro m hm k hk h
  have tab : ∀ m ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 1 42, (3 : ℕ)^m < 2^k → 5 ≤ 2^k-3^m := by decide
  exact_mod_cast tab m hm k hk h
theorem attained : 2^5 - 3^3 = (5:ℕ) := by decide
end SharpBounds
#print axioms SharpBounds.target_bound
