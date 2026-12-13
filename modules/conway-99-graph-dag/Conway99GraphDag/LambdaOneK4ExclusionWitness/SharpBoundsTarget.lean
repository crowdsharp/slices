import Conway99GraphDag.Specs

namespace Conway99GraphDag.LambdaOneK4ExclusionWitness

theorem lambda_one_k4_exclusion_ok : Specs.LambdaOneK4ExclusionWitnessSpec := by
  intro n k mu adj hsrg
  rintro ⟨a, b, c, d, hab, _, _, _, _, hcd, eab, eac, ead, ebc, ebd, _⟩
  let common := Finset.univ.filter fun w => adj a w = true ∧ adj b w = true
  have hcard : common.card = 1 := hsrg.2.2.2.1 a b hab eab
  have hc : c ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eac, ebc⟩
  have hd : d ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ead, ebd⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  rw [hw, Finset.mem_singleton] at hc hd
  exact hcd (hc.trans hd.symm)

end Conway99GraphDag.LambdaOneK4ExclusionWitness

#print axioms Conway99GraphDag.LambdaOneK4ExclusionWitness.lambda_one_k4_exclusion_ok
