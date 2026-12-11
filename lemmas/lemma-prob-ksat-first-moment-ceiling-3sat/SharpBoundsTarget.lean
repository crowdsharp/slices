/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_ksat_first_moment_ceiling_3sat : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_ksat_first_moment_ceiling_3sat := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-ksat-first-moment-ceiling-3sat`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-ksat-first-moment-ceiling-3sat/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Random 3-SAT First-Moment Upper Ceiling: −1 / log₂(7/8) < 5.191 (Above True Threshold ~4.267)
CrowdSharp Structural Lemma `lemma-prob-ksat-first-moment-ceiling-3sat` (Probabilistic Combinatorics & Percolation — `summit-proof-complexity-sat-resolution`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-ksat-first-moment-ceiling-3sat`. -/
def prob_ksat_first_moment_ceiling_3sat : Prop :=
  1 - 1 / ((2 : ℝ) ^ 3) = 7 / 8 ∧ (2 : ℝ) ^ 3 * (693148 / 1000000) < 555 / 100

theorem target_lemma : prob_ksat_first_moment_ceiling_3sat := by
  norm_num [prob_ksat_first_moment_ceiling_3sat]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
