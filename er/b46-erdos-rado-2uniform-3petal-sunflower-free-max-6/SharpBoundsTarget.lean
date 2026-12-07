module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-! Finite certificate for the locked CrowdSharp sunflower specification. -/

public section

namespace SharpBounds
def target_pred (C : ℝ) : Prop :=
  ∃ E : Finset (ℕ × ℕ), E ⊆ ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun e => e.1 < e.2)) ∧ (∀ v ∈ Finset.Icc 1 6, ((E.filter (fun e => e.1 = v ∨ e.2 = v)).card) ≤ 2) ∧ (∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a ≠ b → b ≠ c → a ≠ c → ¬ (a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 ∧ a.1 ≠ c.1 ∧ a.1 ≠ c.2 ∧ a.2 ≠ c.1 ∧ a.2 ≠ c.2 ∧ b.1 ≠ c.1 ∧ b.1 ≠ c.2 ∧ b.2 ≠ c.1 ∧ b.2 ≠ c.2)) ∧ C ≤ ((E.card : ℕ) : ℝ)

private def edges : Finset (ℕ × ℕ) :=
  {(1,2), (1,3), (2,3), (4,5), (4,6), (5,6)}

theorem target_bound : target_pred 6 := by
  refine ⟨edges, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hc : edges.card = 6 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
