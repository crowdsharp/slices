import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Hypercube Q_n Half-Vertex Parity Split 2^{n-1} + 2^{n-1} = 2^n. -/
noncomputable def lemma_w2_graph_hypercube_bipartite_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n

theorem target_lemma : lemma_w2_graph_hypercube_bipartite_spec := by
  intro n hn
  have he : n=(n-1)+1 := by omega
  have hp : 2^n=(2:ℕ)^(n-1)*2 := by conv_lhs => rw [he,pow_succ]
  rw [hp]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
