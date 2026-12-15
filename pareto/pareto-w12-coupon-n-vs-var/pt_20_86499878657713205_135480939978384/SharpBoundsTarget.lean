import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Coupons n vs. Variance Ceiling n² H_n^(2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 30 ≤ y ∧ ∃ n ∈ ({5, 10, 20} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem sumStep (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) = f (n + 1) + ∑ k ∈ Finset.Icc 1 n, f k := by
  have he : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← he, Finset.sum_insert]
  simp

private theorem exactTwenty :
    (20 : ℝ) ^ 2 * (∑ k ∈ Finset.Icc (1 : ℕ) 20, (1 : ℝ) / (k : ℝ) ^ 2) = (86499878657713205 / 135480939978384 : ℝ) := by
  rw [sumStep (19 : ℕ)]
  rw [sumStep (18 : ℕ)]
  rw [sumStep (17 : ℕ)]
  rw [sumStep (16 : ℕ)]
  rw [sumStep (15 : ℕ)]
  rw [sumStep (14 : ℕ)]
  rw [sumStep (13 : ℕ)]
  rw [sumStep (12 : ℕ)]
  rw [sumStep (11 : ℕ)]
  rw [sumStep (10 : ℕ)]
  rw [sumStep (9 : ℕ)]
  rw [sumStep (8 : ℕ)]
  rw [sumStep (7 : ℕ)]
  rw [sumStep (6 : ℕ)]
  rw [sumStep (5 : ℕ)]
  rw [sumStep (4 : ℕ)]
  rw [sumStep (3 : ℕ)]
  rw [sumStep (2 : ℕ)]
  rw [sumStep (1 : ℕ)]
  rw [sumStep (0 : ℕ)]
  norm_num [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]

theorem target_point : pareto_pred (20 : ℝ) (86499878657713205 / 135480939978384 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 20, by simp, le_rfl, ?_⟩
  exact exactTwenty.le

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
