import W10LasotaOpialN9Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W10LasotaOpialN9Dag.TriangularDoubleSumSquareIdentityWitness


theorem tri_double_sum_sq_ok : W10LasotaOpialN9Dag.Specs.TriangularDoubleSumSquareIdentityWitnessSpec := by
  intro d
  have square (m : ℕ) :
      (∑ j ∈ Finset.range m, ((2 : ℝ) * (∑ i ∈ Finset.range j, d i) + d j) * d j) =
        (∑ j ∈ Finset.range m, d j) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  exact square 9

end W10LasotaOpialN9Dag.TriangularDoubleSumSquareIdentityWitness
