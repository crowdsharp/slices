/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_complete_graph_edges_choose2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_complete_graph_edges_choose2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-complete-graph-edges-choose2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-complete-graph-edges-choose2/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Complete Graph K_n Edge Count Identity (2 · |E(K_n)| = n(n − 1)) (`lemma-w6-complete-graph-edges-choose2`):
    Specializes the Handshaking Lemma to K_n where every vertex has degree n − 1. -/
def lemma_w6_complete_graph_edges_choose2_spec : Prop :=
  ∀ n : ℕ, n * (n - 1) = 2 * Nat.choose n 2

theorem target_lemma : lemma_w6_complete_graph_edges_choose2_spec := by
  intro n
  rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]

#print axioms target_lemma

end CrowdSharp.Lemmas
