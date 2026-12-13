import W11DirichletMidpointN14Dag.Specs
import W11DirichletMidpointN14Dag.LeftHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN14Dag.RightHalfDirichletCauchySchwarzWitness
import W11DirichletMidpointN14Dag.TwoHalvesEnergySplitSumIdentityAdapter
import W11DirichletMidpointN14Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    u 0 = 0 → u 14 = 0 →
    (u 7) ^ 2 ≤ ((7 : ℝ) / (2 : ℝ)) * (∑ j ∈ Finset.range 14, (u (j + 1) - u j) ^ 2)

theorem target_theorem : target_conjecture :=
  W11DirichletMidpointN14Dag.ReductionGate.reduction_gate_ok
    W11DirichletMidpointN14Dag.LeftHalfDirichletCauchySchwarzWitness.left_dirichlet_cs_ok
    W11DirichletMidpointN14Dag.RightHalfDirichletCauchySchwarzWitness.right_dirichlet_cs_ok
    W11DirichletMidpointN14Dag.TwoHalvesEnergySplitSumIdentityAdapter.two_halves_split_ok

end SharpBounds
