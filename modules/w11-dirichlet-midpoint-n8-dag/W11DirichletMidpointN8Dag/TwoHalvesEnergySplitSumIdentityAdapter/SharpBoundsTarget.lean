import W11DirichletMidpointN8Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN8Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN8Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 4 4).symm

end W11DirichletMidpointN8Dag.TwoHalvesEnergySplitSumIdentityAdapter
