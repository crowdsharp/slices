import ThomassenCycleChordDag.Specs

open scoped Classical

namespace ThomassenCycleChordDag.ThreeConnectedMinDegreeThreeWitness


theorem min_deg3_3connected_ok : ThomassenCycleChordDag.Specs.ThreeConnectedMinDegreeThreeWitnessSpec := by
  intro n G hn hconn v
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun u => G.Adj v u)
  change 3 ≤ S.card
  by_contra! hsmall
  have hv : v ∉ S := fun h => (Finset.mem_filter.mp h).2.ne rfl
  have hs : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    have hc := Finset.card_insert_le v S
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hwv : v ≠ w := fun e => hw (by simp [e])
  have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
  rcases (hconn S hsmall v w hv hwS).cases_head with e | ⟨u, hu, _⟩
  · exact hwv e
  · exact hu.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2⟩)

end ThomassenCycleChordDag.ThreeConnectedMinDegreeThreeWitness
