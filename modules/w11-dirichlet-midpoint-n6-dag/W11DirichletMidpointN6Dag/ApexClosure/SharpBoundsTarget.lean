import W11DirichletMidpointN6Dag.Specs
import W11DirichletMidpointN6Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN6Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN6Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 6 = 0 →
    (u 3) ^ 2 ≤ ((3 : ℝ) / (2 : ℝ)) * (∑ j ∈ Finset.range 6, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN6Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN6Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN6Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN6Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
