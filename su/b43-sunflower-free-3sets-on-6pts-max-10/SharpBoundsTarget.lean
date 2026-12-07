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
  ∃ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.Icc 0 5 ∧ A.card = 3) ∧ (∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, A ≠ B → B ≠ D → A ≠ D → ¬ (A ∩ B = A ∩ D ∧ A ∩ D = B ∩ D)) ∧ C ≤ ((F.card : ℕ) : ℝ)

private def family : Finset (Finset ℕ) :=
  {{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, 
    {1,2,5}, {1,3,4}, {1,4,5}, {2,3,4}, {2,3,5}}

theorem target_bound : target_pred 10 := by
  refine ⟨family, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hc : family.card = 10 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
