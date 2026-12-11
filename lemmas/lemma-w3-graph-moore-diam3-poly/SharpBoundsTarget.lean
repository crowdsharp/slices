import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w3_graph_moore_diam3_poly/ -/



namespace CrowdSharp.Lemmas

/-- Diameter-3 Moore Polynomial Identity 1 + d + d(d-1) + d(d-1)² = d³ - d² + d + 1. -/
noncomputable def lemma_w3_graph_moore_diam3_poly_spec : Prop :=
  ∀ d : ℤ, 1 + d + d * (d - 1) + d * (d - 1) ^ 2 = d ^ 3 - d ^ 2 + d + 1

theorem target_lemma : lemma_w3_graph_moore_diam3_poly_spec := by
  intro d
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
