import W11DirichletMidpointN2Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN2Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN2Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 1 1).symm

end W11DirichletMidpointN2Dag.TwoHalvesEnergySplitSumIdentityAdapter
