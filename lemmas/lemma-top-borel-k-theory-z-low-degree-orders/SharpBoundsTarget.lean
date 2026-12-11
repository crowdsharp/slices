import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-borel-k-theory-z-low-degree-orders`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-borel-k-theory-z-low-degree-orders/ (exclude .lake/) -/



/-!
# Low-Degree Integer K-Theory Invariants Check (rk K₀(ℤ) = 1, |K₁(ℤ)| = 2, |K₂(ℤ)| = 2, |K₃(ℤ)| = 48, |K₄(ℤ)| = 1)
CrowdSharp Stage 0 structural lemma `lemma-top-borel-k-theory-z-low-degree-orders` feeding `summit-algebraic-k-theory-quillen-milnor`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-borel-k-theory-z-low-degree-orders`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) * 2 * 2 * 48 * 1 = 192) ∧ ((48 : ℝ) / (2 * 2) = 12)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
