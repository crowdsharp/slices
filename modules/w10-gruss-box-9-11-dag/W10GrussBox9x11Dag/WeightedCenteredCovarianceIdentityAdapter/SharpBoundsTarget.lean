import W10GrussBox9x11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W10GrussBox9x11Dag.WeightedCenteredCovarianceIdentityAdapter


theorem centered_cov_id_ok : W10GrussBox9x11Dag.Specs.WeightedCenteredCovarianceIdentityAdapterSpec := by
  intro n w u v hmass
  let U := ∑ i : Fin n, w i * u i
  let V := ∑ i : Fin n, w i * v i
  change (∑ i : Fin n, w i * u i * v i) - U * V =
    ∑ i : Fin n, w i * (u i - U) * (v i - V)
  have expand (i : Fin n) :
      w i * (u i - U) * (v i - V) =
        w i * u i * v i - V * (w i * u i) - U * (w i * v i) + (U * V) * w i := by
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
  change (∑ i : Fin n, w i * u i * v i) - U * V =
    (∑ i : Fin n, w i * u i * v i) - V * U - U * V + (U * V) * 1
  ring

end W10GrussBox9x11Dag.WeightedCenteredCovarianceIdentityAdapter
