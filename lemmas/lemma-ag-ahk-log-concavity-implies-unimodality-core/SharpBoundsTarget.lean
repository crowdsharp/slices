import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-ahk-log-concavity-implies-unimodality-core`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-ahk-log-concavity-implies-unimodality-core/ (exclude .lake/) -/



/-!
# Positive Log-Concave Triple Arithmetic-Geometric Dominance (w₁² ≥ w₀ w₂ > 0 ⇒ w₁ / w₀ ≥ w₂ / w₁)
CrowdSharp Stage 0 structural lemma `lemma-ag-ahk-log-concavity-implies-unimodality-core` feeding `summit-arithmetic-geometry-perfectoid-motives-selmer-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-ahk-log-concavity-implies-unimodality-core`. -/
def lemma_statement : Prop :=
  ∀ w0 w1 w2 : ℝ, 0 < w0 → 0 < w1 → w0 * w2 ≤ w1 ^ 2 → w2 / w1 ≤ w1 / w0

theorem target_lemma : lemma_statement := by
  intro w0 w1 w2 h0 h1 h
  apply (div_le_div_iff₀ h1 h0).2
  simpa only [pow_two, mul_comm w2 w0] using h

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
