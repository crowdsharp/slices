import W11DirichletMidpointN10Dag.Specs
import W11DirichletMidpointN10Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN10Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN10Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 10 = 0 →
    (u 5) ^ 2 ≤ ((5 : ℝ) / (2 : ℝ)) * (∑ j ∈ Finset.range 10, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN10Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN10Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN10Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN10Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
