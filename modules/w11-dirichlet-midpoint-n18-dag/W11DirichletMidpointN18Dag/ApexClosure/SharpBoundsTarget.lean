import W11DirichletMidpointN18Dag.Specs
import W11DirichletMidpointN18Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN18Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN18Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN18Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 18 = 0 →
    (u 9) ^ 2 ≤ ((9 : ℝ) / (2 : ℝ)) * (∑ j ∈ Finset.range 18, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN18Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN18Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN18Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN18Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
