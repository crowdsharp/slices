import W11DirichletMidpointN16Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN16Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN16Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 8 8).symm

end W11DirichletMidpointN16Dag.TwoHalvesEnergySplitSumIdentityAdapter
