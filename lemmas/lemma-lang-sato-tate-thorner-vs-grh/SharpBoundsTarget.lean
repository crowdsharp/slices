/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lang_sato_tate_thorner_vs_grh : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lang_sato_tate_thorner_vs_grh := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-lang-sato-tate-thorner-vs-grh`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-lang-sato-tate-thorner-vs-grh/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Effective Sato–Tate Exponent Ordering: 0 < 1/4 < 1/2 < 3/4
CrowdSharp Structural Lemma `lemma-lang-sato-tate-thorner-vs-grh` (Langlands Program — `summit-sato-tate-generalized`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-sato-tate-thorner-vs-grh`. -/
def lang_sato_tate_thorner_vs_grh : Prop :=
  (0 : ℝ) < (1 : ℝ) / 4 ∧ (1 : ℝ) / 4 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < (3 : ℝ) / 4

theorem target_lemma : lang_sato_tate_thorner_vs_grh := by
  norm_num [lang_sato_tate_thorner_vs_grh]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
