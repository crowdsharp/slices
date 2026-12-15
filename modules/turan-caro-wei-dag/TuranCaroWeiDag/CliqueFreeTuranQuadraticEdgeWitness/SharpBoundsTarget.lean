import TuranCaroWeiDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness

theorem clique_free_turan_ok : Specs.CliqueFreeTuranQuadraticEdgeWitnessSpec := by
  classical
  intro r n adj _ hloop hsym hK
  let G : SimpleGraph (Fin n) := ⟨fun u v => adj u v = true,
    ⟨fun u v h => (hsym u v).symm.trans h⟩, ⟨fun u h => by simp [hloop u] at h⟩⟩
  have hc : G.CliqueFree (r+1) := fun K h => hK ⟨K, h.2, fun _ hu _ hv hne => h.1 hu hv hne⟩
  have he : G.edgeFinset.card ≤ SimpleGraph.turanNumber n r := by simpa using hc.card_edgeFinset_le
  change r * (Finset.univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card ≤ _
  rw [← G.two_mul_card_edgeFinset, ← Nat.mul_assoc, Nat.mul_comm r 2]
  exact (Nat.mul_le_mul_left _ he).trans SimpleGraph.mul_turanNumber_le

#print axioms clique_free_turan_ok
end TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness
