import W11DirichletMidpointN2Dag.Specs
import W11DirichletMidpointN2Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN2Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN2Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 2 = 0 →
    (u 1) ^ 2 ≤ ((1 : ℝ) / (2 : ℝ)) * (∑ j ∈ Finset.range 2, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN2Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN2Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN2Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN2Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
