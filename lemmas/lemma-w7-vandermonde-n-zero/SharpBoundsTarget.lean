/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_vandermonde_n_zero_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_vandermonde_n_zero_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-vandermonde-n-zero`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-vandermonde-n-zero/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Vandermonde Base Case at n = 0 (C(m, r) · C(0, 0) = C(m, r)) (`lemma-w7-vandermonde-n-zero`):
    Certifies the n = 0 base case of Chu–Vandermonde convolution. -/
def lemma_w7_vandermonde_n_zero_spec : Prop :=
  ∀ (m r : ℕ), Nat.choose m r * Nat.choose 0 0 = Nat.choose m r

theorem target_lemma : lemma_w7_vandermonde_n_zero_spec := by
  intro m r
  simp

#print axioms target_lemma

end CrowdSharp.Lemmas
