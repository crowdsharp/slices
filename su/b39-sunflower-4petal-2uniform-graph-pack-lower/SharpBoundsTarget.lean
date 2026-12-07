module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-! Proof for the locked CrowdSharp sunflower specification. -/

public section

namespace SharpBounds
def target_pred (C : ℝ) : Prop :=
  ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e ⊆ Finset.Icc 1 8 ∧ e.card = 2) ∧ (∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, ∀ E ∈ F, A ≠ B ∧ A ≠ D ∧ A ≠ E ∧ B ≠ D ∧ B ≠ E ∧ D ≠ E → ¬ (A ∩ B = A ∩ D ∧ A ∩ B = A ∩ E ∧ A ∩ B = B ∩ D ∧ A ∩ B = B ∩ E ∧ A ∩ B = D ∩ E)) ∧ C ≤ (F.card : ℝ)

private def twoTriangles : Finset (Finset ℕ) :=
  {{1,2}, {1,3}, {2,3}, {4,5}, {4,6}, {5,6}}

private def family : Finset (Finset ℕ) :=
  twoTriangles ∪ {{1,7}, {2,7}, {4,7}, {3,5}}

theorem target_bound : target_pred 10 := by
  refine ⟨family, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hc : family.card = 10 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
