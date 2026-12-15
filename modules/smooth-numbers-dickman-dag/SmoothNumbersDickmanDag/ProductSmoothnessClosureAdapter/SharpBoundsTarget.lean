import SmoothNumbersDickmanDag.Specs

namespace SmoothNumbersDickmanDag.ProductSmoothnessClosureAdapter

theorem product_smoothness_closure_ok : Specs.ProductSmoothnessClosureAdapterSpec := by
  intro y a b ha hb hsa hsb p hp
  have hpos : a * b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hdvd with hpa | hpb
  · exact hsa p (Nat.mem_primeFactors.mpr ⟨hprime, hpa, by omega⟩)
  · exact hsb p (Nat.mem_primeFactors.mpr ⟨hprime, hpb, by omega⟩)

#print axioms product_smoothness_closure_ok

end SmoothNumbersDickmanDag.ProductSmoothnessClosureAdapter
