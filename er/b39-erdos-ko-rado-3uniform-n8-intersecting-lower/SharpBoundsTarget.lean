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
  ∃ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.Icc 1 8 ∧ A.card = 3) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧ C ≤ (F.card : ℝ)

private def family : Finset (Finset ℕ) :=
  {{1,2,3}, {1,2,4}, {1,2,5}, {1,2,6}, {1,2,7}, {1,2,8}, {1,3,4},
    {1,3,5}, {1,3,6}, {1,3,7}, {1,3,8}, {1,4,5}, {1,4,6}, {1,4,7},
    {1,4,8}, {1,5,6}, {1,5,7}, {1,5,8}, {1,6,7}, {1,6,8}, {1,7,8}}

theorem target_bound : target_pred 21 := by
  refine ⟨family, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hc : family.card = 21 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
