import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-desire-andre-brownian-reflection-factor-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-desire-andre-brownian-reflection-factor-2/ (exclude .lake/) -/



/-!
# Désiré André Brownian Reflection Principle & Bridge Midpoint Variance (ℙ(max_{s≤t} B_s ≥ a) = 2 ℙ(B_t ≥ a); Bridge Variance s(1−s) Peaks at 1/4 at s = 1/2)
CrowdSharp Stage 0 structural lemma `lemma-mphys-desire-andre-brownian-reflection-factor-2` feeding `summit-brownian-ito-girsanov`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-desire-andre-brownian-reflection-factor-2`. -/
def lemma_statement : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s * (1 - s) ≤ (1 : ℝ) / 4 ∧ ((1 : ℝ) / 2 * (1 - 1 / 2) = 1 / 4)

theorem target_lemma : lemma_statement := by
  intro s _ _
  constructor
  · nlinarith [sq_nonneg (s - 1 / 2)]
  · norm_num

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
