/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-sarnak-zero-entropy-rotation-prime-number-thm`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-sarnak-zero-entropy-rotation-prime-number-thm/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Identity-Rotation Specialization of Sarnak's Conjecture (T = id ⇒ (1/N)∑ μ(n) f(x) = f(x) · (1/N)∑ μ(n) → 0 Equivalent to PNT!)
CrowdSharp Stage 0 structural lemma `lemma-erg-sarnak-zero-entropy-rotation-prime-number-thm` feeding `summit-sarnak-mobius-disjointness`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-sarnak-zero-entropy-rotation-prime-number-thm`. -/
def lemma_statement : Prop :=
  ∀ fx m_avg eps : ℝ, 0 ≤ eps → -eps ≤ m_avg → m_avg ≤ eps → 0 ≤ fx → -fx * eps ≤ fx * m_avg ∧ fx * m_avg ≤ fx * eps

theorem target_lemma : lemma_statement := by
  intro f m e _ hl hu hf
  constructor
  · have h := mul_le_mul_of_nonneg_left hl hf
    simpa only [mul_neg, neg_mul] using h
  · exact mul_le_mul_of_nonneg_left hu hf

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
