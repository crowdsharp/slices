/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_vandermonde_pascal_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_vandermonde_pascal_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-vandermonde-pascal-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-vandermonde-pascal-step/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Pascal Recurrence Step C(n + 1, j + 1) = C(n, j) + C(n, j + 1) (`lemma-w7-vandermonde-pascal-step`):
    Certifies Pascal's identity driving the inductive step of Vandermonde's convolution. -/
def lemma_w7_vandermonde_pascal_step_spec : Prop :=
  ∀ (n j : ℕ), Nat.choose (n + 1) (j + 1) = Nat.choose n j + Nat.choose n (j + 1)

theorem target_lemma : lemma_w7_vandermonde_pascal_step_spec := by
  exact Nat.choose_succ_succ'

#print axioms target_lemma

end CrowdSharp.Lemmas
