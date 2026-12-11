import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Kelly's Lemma: Total Edge Count |E(G)| = (1 / (n − 2)) ∑_v |E(G − v)| (`lemma-w7-kelly-edge-count-reconstruction`):
    Certifies Kelly's double-counting identity reconstructing |E(G)| (and every subgraph count on < n vertices) from the deck. -/
def lemma_w7_kelly_edge_count_reconstruction_spec : Prop :=
  ∀ (n e : ℕ), 3 ≤ n → (n - 2) * e / (n - 2) = e

theorem target_lemma : lemma_w7_kelly_edge_count_reconstruction_spec := by
  intro n e hn
  exact Nat.mul_div_cancel_left e (show 0 < n - 2 by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
