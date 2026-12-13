import W10GrussBox10x12Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace W10GrussBox10x12Dag.WeightedCenteredCovarianceIdentityAdapter

theorem centered_cov_id_ok : Specs.WeightedCenteredCovarianceIdentityAdapterSpec := by
  intro n w u v hmass
  let A := ∑ i : Fin n, w i * u i
  let B := ∑ i : Fin n, w i * v i
  change (∑ i : Fin n, w i * u i * v i) - A * B =
    ∑ i : Fin n, w i * (u i - A) * (v i - B)
  symm
  calc
    _ = ∑ i : Fin n, (w i * u i * v i - (w i * u i) * B - (w i * v i) * A + w i * (A * B)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
      change (∑ i : Fin n, w i * u i * v i) - A * B - B * A + 1 * (A * B) = _
      ring

#print axioms centered_cov_id_ok
end W10GrussBox10x12Dag.WeightedCenteredCovarianceIdentityAdapter
