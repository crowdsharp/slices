import W11DirichletMidpointN20Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN20Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN20Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 10 10).symm

end W11DirichletMidpointN20Dag.TwoHalvesEnergySplitSumIdentityAdapter
