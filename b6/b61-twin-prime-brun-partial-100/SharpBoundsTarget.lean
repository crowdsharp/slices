import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Inv

namespace SharpBounds

/-- Partial Brun twin-prime reciprocal sum up to `100` (`C ≈ 1.3309`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 98
  C ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)), ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ))

private def twinStarts : Finset ℕ := {3, 5, 11, 17, 29, 41, 59, 71}

private theorem twinStarts_eq :
    (Finset.Icc 1 98).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) = twinStarts := by
  ext p
  by_cases hp : p ∈ Finset.Icc (1 : ℕ) 98
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_Icc.mp hp
    interval_cases p <;> norm_num [Finset.mem_filter, Finset.mem_Icc, twinStarts]
  · simp only [Finset.mem_filter, hp, false_and]
    refine ⟨False.elim, fun h => ?_⟩
    apply hp
    simp only [twinStarts, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h <;> subst p <;> norm_num [Finset.mem_Icc]

private theorem exact_sum :
    (∑ p ∈ (Finset.Icc 1 98).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)),
      ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ))) =
    190843701043052923832 / 143384735125371745005 := by
  rw [twinStarts_eq]
  norm_num [twinStarts, Finset.sum_insert]

theorem target_bound : target_pred (190843701043052923832 / 143384735125371745005) := by
  exact le_of_eq exact_sum.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
