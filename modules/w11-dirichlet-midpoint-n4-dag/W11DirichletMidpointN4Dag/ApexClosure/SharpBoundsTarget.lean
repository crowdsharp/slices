import W11DirichletMidpointN4Dag.Specs
import W11DirichletMidpointN4Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN4Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN4Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 4 = 0 →
    (u 2) ^ 2 ≤ (1 : ℝ) * (∑ j ∈ Finset.range 4, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN4Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN4Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN4Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN4Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
