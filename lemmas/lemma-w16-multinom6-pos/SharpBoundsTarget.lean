/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_multinom6_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- 6-Multinomial > 0 -/
noncomputable def lemma_w16_multinom6_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.factorial (6 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 6)

theorem target_lemma : lemma_w16_multinom6_pos_spec := by
  intro n
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
