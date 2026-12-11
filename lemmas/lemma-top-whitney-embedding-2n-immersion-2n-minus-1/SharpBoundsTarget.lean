import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-whitney-embedding-2n-immersion-2n-minus-1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-whitney-embedding-2n-immersion-2n-minus-1/ (exclude .lake/) -/



/-!
# Sharp Whitney Smooth Embedding 2n & Immersion 2n − 1 Dimensions (At n = 3: Embed ℝ⁶; At n = 4: Immerse ℝ⁷!)
CrowdSharp Stage 0 structural lemma `lemma-top-whitney-embedding-2n-immersion-2n-minus-1` feeding `summit-morse-lefschetz-whitney-knots`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-whitney-embedding-2n-immersion-2n-minus-1`. -/
def lemma_statement : Prop :=
  ((2 * (3 : ℝ) = 6)) ∧ ((2 * (4 : ℝ) - 1 = 7)) ∧ (∀ n : ℝ, 1 ≤ n → 2 * n - 1 < 2 * n)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, by norm_num, fun n _ => ?_⟩
  linarith

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
