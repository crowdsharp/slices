import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_graph_moore_girth5_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_graph_moore_girth5_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-graph-moore-girth5-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-graph-moore-girth5-identity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Moore Girth-5 Identity 1 + d + d(d-1) = d² + 1. -/
noncomputable def lemma_graph_moore_girth5_identity_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → 1 + d + d * (d - 1) = d ^ 2 + 1

theorem target_lemma : lemma_graph_moore_girth5_identity_spec := by
  intro d hd
  have hm : d ≤ d*d := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hd
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.pow_two]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
