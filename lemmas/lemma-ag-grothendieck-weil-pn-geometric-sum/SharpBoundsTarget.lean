import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-grothendieck-weil-pn-geometric-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-grothendieck-weil-pn-geometric-sum/ (exclude .lake/) -/



/-!
# Étale Point-Count of Projective n-Space Over 𝔽_q ((q³ − 1)/(q − 1) = 1 + q + q² Equals Betti Sum 3 at q → 1)
CrowdSharp Stage 0 structural lemma `lemma-ag-grothendieck-weil-pn-geometric-sum` feeding `summit-arithmetic-geometry-perfectoid-motives-selmer-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-grothendieck-weil-pn-geometric-sum`. -/
def lemma_statement : Prop :=
  ∀ q : ℝ, q ≠ 1 → (q ^ 3 - 1) / (q - 1) = 1 + q + q ^ 2

theorem target_lemma : lemma_statement := by
  intro q hq
  apply (div_eq_iff (sub_ne_zero.mpr hq)).2
  ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
