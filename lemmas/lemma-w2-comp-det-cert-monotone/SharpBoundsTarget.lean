import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_det_cert_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_det_cert_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-det-cert-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-det-cert-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Monotonicity of Quadratic Query-Certificate Cap c². -/
noncomputable def lemma_w2_comp_det_cert_monotone_spec : Prop :=
  ∀ a b : ℕ, a ≤ b → a ^ 2 ≤ b ^ 2

theorem target_lemma : lemma_w2_comp_det_cert_monotone_spec := by
  intro a b hab
  exact Nat.pow_le_pow_left hab 2

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
