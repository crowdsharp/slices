/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_moment_tail_k3_anti/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Third-Moment Concentration Tail 1/(1 + k³) Antitonicity -/
noncomputable def lemma_w16_moment_tail_k3_anti_spec : Prop :=
  ∀ n : ℕ, ((1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) ^ 3))) ≤ ((1 : ℝ) / (1 + ((n : ℝ) ^ 3)))

theorem target_lemma : lemma_w16_moment_tail_k3_anti_spec := by
  intro n
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ n by positivity)
    (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) 3
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
