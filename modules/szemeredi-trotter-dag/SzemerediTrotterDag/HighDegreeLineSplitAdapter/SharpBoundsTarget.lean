import SzemerediTrotterDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace SzemerediTrotterDag.HighDegreeLineSplitAdapter
open SzemerediTrotterDag.Specs
theorem high_degree_line_split_ok : HighDegreeLineSplitAdapterSpec := by
  intro P L
  let c := fun l : ℝ × ℝ × ℝ =>
    (P.filter (fun p => l.1 * p.1 + l.2.1 * p.2 + l.2.2 = 0)).card
  let high := L.filter (fun l => 2 ≤ c l)
  change high.card ≤ L.card ∧ (ptLineIncidences P L : ℝ) ≤ L.card + (ptLineIncidences P high : ℝ)
  have hinc (lines : Finset (ℝ × ℝ × ℝ)) :
      ptLineIncidences P lines = ∑ l ∈ lines, c l := by
    calc
      _ = ∑ pl ∈ P.product lines,
          (if pl.2.1 * pl.1.1 + pl.2.2.1 * pl.1.2 + pl.2.2.2 = 0 then (1 : ℕ) else 0) := by
        simp [ptLineIncidences]
      _ = _ := by
        rw [Finset.product_eq_sprod, Finset.sum_product_right]
        simp [c]
  have hbound : (∑ l ∈ L, c l) ≤ ∑ l ∈ L, (1 + if 2 ≤ c l then c l else 0) := by
    apply Finset.sum_le_sum
    intro l _
    split <;> omega
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hbound
  have htotal : ptLineIncidences P L ≤ L.card + ptLineIncidences P high := by
    simpa only [high, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, ← hinc] using hbound
  exact ⟨Finset.card_filter_le _ _, by exact_mod_cast htotal⟩
#print axioms high_degree_line_split_ok
end SzemerediTrotterDag.HighDegreeLineSplitAdapter
