import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Double-Tree Eulerian Shortcut Metric TSP Approximation Ratio (2 · MST / OPT_TSP ≤ C · ((n − 1)/n), C = 2) (`double-tree-metric-tsp-approx-factor`):
    Exact sharp constant C = 2 in the double-tree metric TSP bound 2 * W_MST <= C * (1 - 1/n) * W_TSP. -/
def DoubleTreeMetricTspApproxFactorBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ (n : ℕ) (w : Fin (n + 2) → ℝ) (w_mst : ℝ),
    (∀ i : Fin (n + 2), 0 ≤ w i) →
    (∀ i_del : Fin (n + 2), w_mst ≤ ∑ i ∈ Finset.univ.erase i_del, w i) →
    2 * w_mst ≤ C * (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (∑ i : Fin (n + 2), w i)

end SharpBounds

namespace SharpBounds
private theorem deleted : ∀ (n : ℕ) (w : Fin (n+1)→ℝ), ∃ i : Fin (n+1),
    (∑ j ∈ Finset.univ.erase i,w j) ≤ (n:ℝ)/((n+1:ℕ):ℝ)*(∑ j,w j) := by
  intro n w
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨i,?_⟩
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hmax j hj)
  have bound : (∑ j, w j)≤((n:ℝ)+1)*w i := by simpa using hsum
  have erase := Finset.sum_erase_add (s:=Finset.univ) w hi
  have pos : 0<(n:ℝ)+1 := by positivity
  rw [Nat.cast_add_one,div_mul_eq_mul_div,le_div_iff₀ pos]
  have recomb := congrArg (fun t : ℝ => (n:ℝ)*t) erase
  nlinarith only [bound,erase,recomb]
theorem target_bound : DoubleTreeMetricTspApproxFactorBound (2) := by
  refine ⟨le_rfl,?_⟩
  intro n w v _ h
  obtain ⟨i,hi⟩ := deleted (n+1) w
  have e := (h i).trans hi
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
