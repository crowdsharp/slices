import ErdosDistinctDistancesDag.Specs

namespace ErdosDistinctDistancesDag.NonemptyOffDiagAtLeastOneDistanceWitness

open Specs

theorem n_ge3_at_least_1_dist_ok : NonemptyOffDiagAtLeastOneDistanceWitnessSpec := by
  classical
  intro n P hn hP
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  have hoff : P.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  exact Finset.one_le_card.mpr (hoff.image _)

#print axioms n_ge3_at_least_1_dist_ok

end ErdosDistinctDistancesDag.NonemptyOffDiagAtLeastOneDistanceWitness
