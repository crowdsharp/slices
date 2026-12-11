/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_moment_tail_k3_le_1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Third-Moment Concentration Tail 1/(1 + k³) ≤ 1 -/
noncomputable def lemma_w16_moment_tail_k3_le_1_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + ((n : ℝ) ^ 3))) ≤ 1

theorem target_lemma : lemma_w16_moment_tail_k3_le_1_spec := by
  intro n
  have h : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  apply (div_le_iff₀ (by positivity)).2
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
