import W11DirichletMidpointN10Dag.Specs

namespace W11DirichletMidpointN10Dag.TwoHalvesEnergySplitSumIdentityAdapter

theorem two_halves_split_ok : W11DirichletMidpointN10Dag.Specs.TwoHalvesEnergySplitSumIdentityAdapterSpec := by
  intro u
  exact (Finset.sum_range_add (fun j : ℕ => (u (j + 1) - u j) ^ 2) 5 5).symm

#print axioms two_halves_split_ok

end W11DirichletMidpointN10Dag.TwoHalvesEnergySplitSumIdentityAdapter
