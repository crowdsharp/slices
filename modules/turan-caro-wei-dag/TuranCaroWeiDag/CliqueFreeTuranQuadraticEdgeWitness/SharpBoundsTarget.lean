import TuranCaroWeiDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open scoped Classical

namespace TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness


theorem clique_free_turan_ok : TuranCaroWeiDag.Specs.CliqueFreeTuranQuadraticEdgeWitnessSpec := by
  intro r n adj _ hloop hsym hno
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => adj a b = true
      symm := ⟨fun a b hab => (hsym a b).symm.trans hab⟩
      loopless := ⟨fun a ha => Bool.noConfusion ((hloop a).symm.trans ha)⟩ }
  let : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adj a b = true))
  have hfree : G.CliqueFree (r + 1) := fun K hK =>
    hno ⟨K, hK.card_eq, fun a ha b hb hne => hK.isClique ha hb hne⟩
  have he : G.edgeFinset.card ≤ SimpleGraph.turanNumber n r := by
    simpa only [Fintype.card_fin] using hfree.card_edgeFinset_le
  have hdir : 2 * G.edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => adj e.1 e.2 = true)).card := by
    exact G.two_mul_card_edgeFinset
  calc
    _ = (2 * r) * G.edgeFinset.card := by rw [← hdir]; ac_rfl
    _ ≤ (2 * r) * SimpleGraph.turanNumber n r := Nat.mul_le_mul_left _ he
    _ ≤ _ := SimpleGraph.mul_turanNumber_le

end TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness
