/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_wiener_hypercube_ge_edges_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_wiener_hypercube_ge_edges_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-wiener-hypercube-ge-edges`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-wiener-hypercube-ge-edges/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Ring.Nat

namespace CrowdSharp.Lemmas

/-- Hypercube Wiener Index Dominates Edge Count: n·4^{n-1} ≥ n·2^{n-1}. -/
noncomputable def lemma_w4_graph_wiener_hypercube_ge_edges_spec : Prop :=
  ∀ n : ℕ, n * 2 ^ (n - 1) ≤ n * 4 ^ (n - 1)

theorem target_lemma : lemma_w4_graph_wiener_hypercube_ge_edges_spec := by
  intro n
  exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by decide) (n-1))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
