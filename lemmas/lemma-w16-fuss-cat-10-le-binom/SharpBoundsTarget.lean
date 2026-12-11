/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_fuss_cat_10_le_binom/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- C^(10)_n ≤ C(10n,n) -/
noncomputable def lemma_w16_fuss_cat_10_le_binom_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (10 * n) n) : ℝ) / ((9 * n + 1) : ℝ) ≤ ((Nat.choose (10 * n) n) : ℝ)

theorem target_lemma : lemma_w16_fuss_cat_10_le_binom_spec := by
  intro n
  apply div_le_self (by positivity)
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
