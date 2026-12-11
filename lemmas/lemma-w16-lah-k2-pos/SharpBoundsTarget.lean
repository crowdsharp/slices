/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_lah_k2_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- L(n,2) > 0 -/
noncomputable def lemma_w16_lah_k2_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < ((Nat.choose (n - 1) (2 - 1)) : ℝ) * ((Nat.factorial n) : ℝ) / ((Nat.factorial 2) : ℝ)

private theorem lah_two_ge_one (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (Nat.choose (n - 1) (2 - 1) : ℝ) * (n.factorial : ℝ) / (Nat.factorial 2 : ℝ) := by
  have hchoose : (1 : ℝ) ≤ (Nat.choose (n - 1) (2 - 1) : ℝ) := by
    rw [show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
    exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hfact : (2 : ℝ) ≤ n.factorial := by
    have h : 2 ≤ n.factorial := hn.trans (Nat.self_le_factorial n)
    exact_mod_cast h
  have hprod : (1 : ℝ) * 2 ≤
      (Nat.choose (n - 1) (2 - 1) : ℝ) * (n.factorial : ℝ) :=
    mul_le_mul hchoose hfact (by norm_num) (by positivity)
  change (1 : ℝ) ≤ _ / 2
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 hprod

theorem target_lemma : lemma_w16_lah_k2_pos_spec := by
  intro n hn
  exact lt_of_lt_of_le (by norm_num) (lah_two_ge_one n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
