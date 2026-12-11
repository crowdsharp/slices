/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_mengoli_partial_fraction_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_mengoli_partial_fraction_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-mengoli-partial-fraction`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-mengoli-partial-fraction/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Partial-Fraction Identity (1 / (k (k + 1)) = 1/k − 1/(k + 1) for k ≥ 1) (`lemma-w6-mengoli-partial-fraction`):
    Certifies the partial-fraction decomposition telescoping Mengoli's series. -/
def lemma_w6_mengoli_partial_fraction_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1)

private theorem mengoli_term (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
  ring

theorem target_lemma : lemma_w6_mengoli_partial_fraction_spec  := by
  exact mengoli_term

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
