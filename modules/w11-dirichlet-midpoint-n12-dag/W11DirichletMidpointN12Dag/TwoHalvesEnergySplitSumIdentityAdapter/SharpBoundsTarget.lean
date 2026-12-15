import W11DirichletMidpointN12Dag.Specs

namespace W11DirichletMidpointN12Dag.TwoHalvesEnergySplitSumIdentityAdapter

theorem two_halves_split_ok : W11DirichletMidpointN12Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 6 6).symm

#print axioms two_halves_split_ok

end W11DirichletMidpointN12Dag.TwoHalvesEnergySplitSumIdentityAdapter
