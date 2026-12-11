import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-bezout-plane-intersection-multiplicativity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-bezout-plane-intersection-multiplicativity/ (exclude .lake/) -/



/-!
# Bézout Projective Plane Intersection Multiplicativity (2 · 3 = 6 for Quadric∩Cubic & 3 · 4 = 12 for Cubic∩Quartic)
CrowdSharp Stage 0 structural lemma `lemma-ag-bezout-plane-intersection-multiplicativity` feeding `summit-comm-alg-riemann-roch-brauer`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-bezout-plane-intersection-multiplicativity`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) * 3 = 6) ∧ ((3 : ℝ) * 4 = 12) ∧ (∀ d1 d2 : ℝ, 1 ≤ d1 → 1 ≤ d2 → d1 ≤ d1 * d2)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, by norm_num, fun d1 d2 h1 h2 => ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
