import W11DirichletMidpointN6Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN6Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN6Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 3 3).symm

end W11DirichletMidpointN6Dag.TwoHalvesEnergySplitSumIdentityAdapter
