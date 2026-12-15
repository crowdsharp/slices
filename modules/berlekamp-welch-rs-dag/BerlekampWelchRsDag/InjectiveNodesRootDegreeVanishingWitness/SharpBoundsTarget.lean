import BerlekampWelchRsDag.Specs
import Mathlib.Algebra.Polynomial.Roots

namespace BerlekampWelchRsDag.InjectiveNodesRootDegreeVanishingWitness

theorem inj_nodes_vanish_bw_ok : Specs.InjectiveNodesRootDegreeVanishingWitnessSpec := by
  classical
  intro n x G R hx hroot hcap
  rcases hcap with he | hgt
  · exact he
  by_contra hn
  have hsub : (G.image x).val ⊆ R.roots := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show a ∈ G.image x from ha)
    exact (Polynomial.mem_roots hn).mpr (hroot i hi)
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ hx] at hle
  omega

end BerlekampWelchRsDag.InjectiveNodesRootDegreeVanishingWitness

#print axioms BerlekampWelchRsDag.InjectiveNodesRootDegreeVanishingWitness.inj_nodes_vanish_bw_ok
