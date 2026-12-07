import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimax Prime Divisor max_{0≤j≤12} p_j ≤ C in a Distinct-Prime Grimm Assignment on [114, 126] (`min{max_j p_j : p_0..p_12 distinct primes with p_j | (114 + j)} <= C  (113 -> sharp 59)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j ∈ Finset.Icc 0 12, Nat.Prime (f j) ∧ f j ∣ (114 + j) ∧ (f j : ℝ) ≤ C) ∧ (∀ i ∈ Finset.Icc 0 12, ∀ j ∈ Finset.Icc 0 12, i ≠ j → f i ≠ f j)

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

theorem target_bound : target_pred 59 := by
  refine ⟨fun j => assign (114+j), ?_, ?_⟩
  · have h : ∀ j ∈ Finset.Icc 0 12, Nat.Prime (assign (114+j)) ∧ assign (114+j) ∣ (114+j) ∧ assign (114+j) ≤ 59 := by decide +kernel
    intro j hj
    obtain ⟨p,d,l⟩ := h j hj
    exact ⟨p,d,by exact_mod_cast l⟩
  · decide +kernel
end SharpBounds
#print axioms SharpBounds.target_bound
