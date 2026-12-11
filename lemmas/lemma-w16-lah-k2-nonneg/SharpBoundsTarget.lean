/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_lah_k2_nonneg/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- L(n,2) ≥ 0 -/
noncomputable def lemma_w16_lah_k2_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ((Nat.choose (n - 1) (2 - 1)) : ℝ) * ((Nat.factorial n) : ℝ) / ((Nat.factorial 2) : ℝ)

theorem target_lemma : lemma_w16_lah_k2_nonneg_spec := by
  intro n
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
