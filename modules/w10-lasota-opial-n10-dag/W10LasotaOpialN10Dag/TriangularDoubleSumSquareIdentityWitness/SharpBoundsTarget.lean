import W10LasotaOpialN10Dag.Specs
import Mathlib.Tactic.Ring

namespace W10LasotaOpialN10Dag.TriangularDoubleSumSquareIdentityWitness

theorem tri_double_sum_sq_ok : Specs.TriangularDoubleSumSquareIdentityWitnessSpec := by
  intro d
  have stepSum (n : ℕ) :
      (∑ j ∈ Finset.range n, ((2 : ℝ) * (∑ i ∈ Finset.range j, d i) + d j) * d j) =
        (∑ j ∈ Finset.range n, d j) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  exact stepSum 10

#print axioms tri_double_sum_sq_ok
end W10LasotaOpialN10Dag.TriangularDoubleSumSquareIdentityWitness
