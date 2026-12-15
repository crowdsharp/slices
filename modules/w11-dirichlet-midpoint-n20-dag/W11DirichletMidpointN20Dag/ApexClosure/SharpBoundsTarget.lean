import W11DirichletMidpointN20Dag.Specs
import W11DirichletMidpointN20Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN20Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN20Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN20Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 20 = 0 →
    (u 10) ^ 2 ≤ (5 : ℝ) * (∑ j ∈ Finset.range 20, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN20Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN20Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN20Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN20Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
