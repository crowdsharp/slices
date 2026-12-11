import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-singleton-plotkin-crossover-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-singleton-plotkin-crossover-half/ (exclude .lake/) -/



/-!
# Singleton 1 − δ vs. Binary Plotkin 1 − 2δ Rate Crossover (1 − 2δ ≤ 1 − δ & Vanishes at δ = 1/2)
CrowdSharp Stage 0 structural lemma `lemma-code-singleton-plotkin-crossover-half` feeding `summit-coding-bounds-singleton-plotkin-shannon`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-singleton-plotkin-crossover-half`. -/
def lemma_statement : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ (1 : ℝ) / 2 → 0 ≤ 1 - 2 * d ∧ 1 - 2 * d ≤ 1 - d

theorem target_lemma : lemma_statement := by
  intro d hd hd'
  constructor <;> linarith only [hd,hd']

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
