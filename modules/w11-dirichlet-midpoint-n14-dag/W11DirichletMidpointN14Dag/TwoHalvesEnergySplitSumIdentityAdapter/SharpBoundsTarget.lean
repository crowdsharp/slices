import W11DirichletMidpointN14Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN14Dag.TwoHalvesEnergySplitSumIdentityAdapter


theorem two_halves_split_ok : W11DirichletMidpointN14Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 7 7).symm

end W11DirichletMidpointN14Dag.TwoHalvesEnergySplitSumIdentityAdapter
