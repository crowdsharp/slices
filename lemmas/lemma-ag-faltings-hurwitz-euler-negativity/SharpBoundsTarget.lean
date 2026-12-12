/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-faltings-hurwitz-euler-negativity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-faltings-hurwitz-euler-negativity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Riemann–Hurwitz Hyperbolic Curve Negativity (g ≥ 2 ⇔ 2g − 2 ≥ 2 > 0, Driving Faltings Finiteness & 84(g−1) Automorphism Cap)
CrowdSharp Stage 0 structural lemma `lemma-ag-faltings-hurwitz-euler-negativity` feeding `summit-faltings-mordell-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-faltings-hurwitz-euler-negativity`. -/
def lemma_statement : Prop :=
  ∀ g : ℝ, 2 ≤ g → 2 ≤ 2 * g - 2 ∧ 84 ≤ 84 * (g - 1)

theorem target_lemma : lemma_statement := by
  intro g hg
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
