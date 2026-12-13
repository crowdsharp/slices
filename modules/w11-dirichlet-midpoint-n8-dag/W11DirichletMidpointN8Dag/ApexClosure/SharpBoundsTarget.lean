import W11DirichletMidpointN8Dag.Specs
import W11DirichletMidpointN8Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN8Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN8Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 8 = 0 →
    (u 4) ^ 2 ≤ (2 : ℝ) * (∑ j ∈ Finset.range 8, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN8Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN8Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN8Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN8Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
