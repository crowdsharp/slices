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
  ∃ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.Icc 1 18 ∧ A.card = 3) ∧ (∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, A ≠ B ∧ B ≠ D ∧ A ≠ D → ¬ (A ∩ B = A ∩ D ∧ A ∩ D = B ∩ D)) ∧ C ≤ (F.card : ℝ)

private def family : Finset (Finset ℕ) :=
  {{1,2,3}, {1,2,4}, {1,3,5}, {1,4,6}, {1,5,6}, 
    {2,3,6}, {2,4,5}, {2,5,6}, {3,4,5}, {3,4,6}, 
    {7,8,9}, {7,8,10}, {7,9,11}, {7,10,12}, {7,11,12}, 
    {8,9,12}, {8,10,11}, {8,11,12}, {9,10,11}, {9,10,12}}

theorem target_bound : target_pred 20 := by
  refine ⟨family, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hc : family.card = 20 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
