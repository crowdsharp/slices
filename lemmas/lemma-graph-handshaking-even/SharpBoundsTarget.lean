import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin


namespace CrowdSharp.Lemmas

/-- Handshaking Lemma: Sum of Degrees Equals 2|E|. -/
noncomputable def lemma_graph_handshaking_even_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card

theorem target_lemma : lemma_graph_handshaking_even_spec := by
  intro n G _
  exact G.sum_degrees_eq_twice_card_edges

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
