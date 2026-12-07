import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Injective Prime-Divisor Matching Span L ≥ C Across the Composite Run [114, 114 + L − 1] ⊆ [114, 126] (`max{L <= 13 : exists injective f : [114, 113+L] -> Primes with f(m) | m} >= C  (full Grimm span = 13)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (L : ℕ) (f : ℕ → ℕ), L ≤ 13 ∧ (∀ m ∈ Finset.Icc 114 (113 + L), Nat.Prime (f m) ∧ f m ∣ m) ∧ (∀ m1 ∈ Finset.Icc 114 (113 + L), ∀ m2 ∈ Finset.Icc 114 (113 + L), f m1 = f m2 → m1 = m2) ∧ C ≤ (L : ℝ)

end SharpBounds
namespace SharpBounds
private def assign : ℕ → ℕ
  | 114 => 19
  | 115 => 23
  | 116 => 29
  | 117 => 13
  | 118 => 59
  | 119 => 17
  | 120 => 3
  | 121 => 11
  | 122 => 2
  | 123 => 41
  | 124 => 31
  | 125 => 5
  | 126 => 7
  | _ => 0

theorem target_bound : target_pred 13 := by
  refine ⟨13, assign, by decide, ?_, ?_, by norm_num⟩ <;> decide +kernel
end SharpBounds
#print axioms SharpBounds.target_bound
