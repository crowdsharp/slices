import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-bottcher-wenzel-commutator-2x2-sharp-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-bottcher-wenzel-commutator-2x2-sharp-2/ (exclude .lake/) -/



/-!
# Böttcher–Wenzel Sharp Commutator Norm Factor 2 (‖AB − BA‖_F² ≤ 2 ‖A‖_F² ‖B‖_F², Tight on Orthogonal Pauli/Rank-1 Pairs)
CrowdSharp Stage 0 structural lemma `lemma-pde-bottcher-wenzel-commutator-2x2-sharp-2` feeding `summit-bottcher-wenzel-lieb-thirring`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-bottcher-wenzel-commutator-2x2-sharp-2`. -/
def lemma_statement : Prop :=
  ∀ a2 b2 : ℝ, 0 ≤ a2 → 0 ≤ b2 → a2 * b2 ≤ 2 * a2 * b2

theorem target_lemma : lemma_statement := by
  intro a b ha hb
  linarith only [mul_nonneg ha hb]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
