import BollobasSetPairsDag.Specs
import Mathlib.Algebra.BigOperators.Field

namespace BollobasSetPairsDag.DisjointPermEventsFractionLeOneAdapter

theorem disjoint_perm_frac_ok : Specs.DisjointPermEventsFractionLeOneAdapterSpec := by
  classical
  intro N m E disjoint
  have pairwise : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint E :=
    fun i _ j _ hij => disjoint i j hij
  have count : (∑ i : Fin m, (E i).card) ≤ N.factorial := by
    rw [← Finset.card_biUnion pairwise]
    simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ ((Finset.univ : Finset (Fin m)).biUnion E))
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).2
  rw [one_mul, ← Nat.cast_sum]
  exact Nat.cast_le.mpr count

#print axioms disjoint_perm_frac_ok
end BollobasSetPairsDag.DisjointPermEventsFractionLeOneAdapter
