import W11DirichletMidpointN18Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN18Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN18Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 9 9).symm

end W11DirichletMidpointN18Dag.TwoHalvesEnergySplitSumIdentityAdapter
