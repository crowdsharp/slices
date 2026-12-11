import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-quillen-finite-field-k-group-orders`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-quillen-finite-field-k-group-orders/ (exclude .lake/) -/



/-!
# Quillen's Formula |K_{2i−1}(𝔽_q)| = q^i − 1 Verification (K₁(𝔽₅) = 5¹ − 1 = 4, K₃(𝔽₂) = 2² − 1 = 3, K₅(𝔽₂) = 2³ − 1 = 7)
CrowdSharp Stage 0 structural lemma `lemma-top-quillen-finite-field-k-group-orders` feeding `summit-algebraic-k-theory-quillen-milnor`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-quillen-finite-field-k-group-orders`. -/
def lemma_statement : Prop :=
  (((5 : ℝ) ^ 1 - 1 = 4)) ∧ (((2 : ℝ) ^ 2 - 1 = 3)) ∧ (((2 : ℝ) ^ 3 - 1 = 7))

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
