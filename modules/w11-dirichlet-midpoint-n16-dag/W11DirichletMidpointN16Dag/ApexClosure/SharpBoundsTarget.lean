import W11DirichletMidpointN16Dag.Specs
import W11DirichletMidpointN16Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN16Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN16Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN16Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 16 = 0 →
    (u 8) ^ 2 ≤ (4 : ℝ) * (∑ j ∈ Finset.range 16, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN16Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN16Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN16Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN16Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
