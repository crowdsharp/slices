import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-doob-lp-maximal-constants-p2-p3-p4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-doob-lp-maximal-constants-p2-p3-p4/ (exclude .lake/) -/



/-!
# Doob Sharp L^p Martingale Maximal Constants (p / (p − 1))^p Verification (Equals 4 at p = 2, 27/8 at p = 3, 256/81 at p = 4 — Strictly Decreasing Toward e!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-doob-lp-maximal-constants-p2-p3-p4` feeding `summit-doob-bdg-martingales`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-doob-lp-maximal-constants-p2-p3-p4`. -/
def lemma_statement : Prop :=
  ((((2 : ℝ) / (2 - 1)) ^ 2 = 4) ∧ (((3 : ℝ) / (3 - 1)) ^ 3 = 27 / 8) ∧ (((4 : ℝ) / (4 - 1)) ^ 4 = 256 / 81)) ∧ ((256 : ℝ) / 81 < 27 / 8 ∧ (27 : ℝ) / 8 < 4)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
