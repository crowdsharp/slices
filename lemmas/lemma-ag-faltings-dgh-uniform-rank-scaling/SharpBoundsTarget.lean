/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-faltings-dgh-uniform-rank-scaling`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-faltings-dgh-uniform-rank-scaling/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Dimitrov–Gao–Habegger Uniform Mordell Exponent Monotonicity (c^(1 + r₁) ≤ c^(1 + r₂) for c ≥ 1, r₁ ≤ r₂)
CrowdSharp Stage 0 structural lemma `lemma-ag-faltings-dgh-uniform-rank-scaling` feeding `summit-faltings-mordell-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-faltings-dgh-uniform-rank-scaling`. -/
def lemma_statement : Prop :=
  ∀ c dr : ℝ, 1 ≤ c → 0 ≤ dr → c ≤ c * (1 + dr)

theorem target_lemma : lemma_statement := by
  intro c dr hc h
  apply le_mul_of_one_le_right (by linarith)
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
