import W11DirichletMidpointN12Dag.Specs
import W11DirichletMidpointN12Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN12Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN12Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN12Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 12 = 0 →
    (u 6) ^ 2 ≤ (3 : ℝ) * (∑ j ∈ Finset.range 12, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN12Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN12Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN12Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN12Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
