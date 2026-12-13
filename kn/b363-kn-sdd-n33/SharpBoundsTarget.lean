import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Symmetric Division Deg SDD(K_n) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((33 : ℝ) * ((33 : ℝ) - 1))

end SharpBounds

namespace SharpBounds
theorem complete_graph_symmetric_division_degree (m : ℕ) (hm : 2 ≤ m) :
    (∑ _e ∈ (SimpleGraph.completeGraph (Fin m)).edgeFinset,
      (((m - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) +
        ((m - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))) =
      (m : ℝ) * ((m : ℝ) - 1) := by
  have hd : m - 1 ≠ 0 := by omega
  have hreal : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd
  have hsum := (SimpleGraph.completeGraph (Fin m)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.complete_graph_degree, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  change m * (m - 1) = _ at hsum
  have hc := congrArg (fun k : ℕ => (k : ℝ)) hsum
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one] at hc
  simp only [div_self hreal, Finset.sum_const, nsmul_eq_mul]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_comm]
  exact hc.symm

private theorem exact_index :
    (33 : ℝ) * ((33 : ℝ) - 1) = (1056 : ℝ) := by norm_num

theorem target_bound : target_pred (1056 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1056 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.complete_graph_symmetric_division_degree
