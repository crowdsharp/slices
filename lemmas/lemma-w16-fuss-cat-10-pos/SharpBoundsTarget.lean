/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_fuss_cat_10_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- C^(10)_n > 0 -/
noncomputable def lemma_w16_fuss_cat_10_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.choose (10 * n) n) : ℝ) / ((9 * n + 1) : ℝ)

private theorem fuss_cat_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (Nat.choose (10 * n) n : ℝ) / ((9 * n + 1) : ℝ) := by
  have h : 9 * n + 1 ≤ Nat.choose (10 * n) n := by
    by_cases hn : n = 0
    · subst n
      decide
    calc
      9 * n + 1 = Nat.choose (9 * n + 1) (9 * n) := (Nat.choose_succ_self_right _).symm
      _ ≤ Nat.choose (10 * n) (9 * n) := Nat.choose_le_choose _ (by omega)
      _ = Nat.choose (10 * n) n := by
        simpa only [show 10 * n - n = 9 * n by omega] using
          (Nat.choose_symm (show n ≤ 10 * n by omega))
  have hc : ((9 * n + 1 : ℕ) : ℝ) ≤ (Nat.choose (10 * n) n : ℝ) := by
    exact_mod_cast h
  apply (le_div_iff₀ (by positivity)).2
  push_cast at hc
  simpa only [one_mul] using hc

theorem target_lemma : lemma_w16_fuss_cat_10_pos_spec := by
  intro n
  exact lt_of_lt_of_le (by norm_num) (fuss_cat_ge_one n)

#print axioms target_lemma

end CrowdSharp.Lemmas
