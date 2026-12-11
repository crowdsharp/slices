/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hendecagonal_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hendecagonal Numbers P₁₁(n) > 0 -/
noncomputable def lemma_w16_hendecagonal_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ((n : ℝ) * (9 * (n : ℝ) - 7) / 2)

private theorem term_ge_one {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ (k : ℝ) * (9 * (k : ℝ) - 7) / 2 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 9 * (k : ℝ) - 7 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) h0]

theorem target_lemma : lemma_w16_hendecagonal_pos_spec := by
  intro n hn
  exact lt_of_lt_of_le (by norm_num) (term_ge_one hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
