import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-gauss-map-invariant-measure-normalization`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-gauss-map-invariant-measure-normalization/ (exclude .lake/) -/



/-!
# Gauss Continued-Fraction Measure Telescoping Check on [0, 1] (1/(1 + 1) = 1/2 & ln 2 Density Normalization Core)
CrowdSharp Stage 0 structural lemma `lemma-erg-gauss-map-invariant-measure-normalization` feeding `summit-ergodic-entropy-gauss-cat`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-gauss-map-invariant-measure-normalization`. -/
def lemma_statement : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (1 : ℝ) / 2 ≤ 1 / (1 + x) ∧ 1 / (1 + x) ≤ 1

theorem target_lemma : lemma_statement := by
  intro x hx hx'
  have hp : 0 < 1+x := by linarith only [hx]
  constructor
  · apply (le_div_iff₀ hp).2
    linarith only [hx']
  · apply (div_le_iff₀ hp).2
    linarith only [hx]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
