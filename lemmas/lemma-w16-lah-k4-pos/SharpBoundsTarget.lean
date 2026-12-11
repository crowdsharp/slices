/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_lah_k4_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- L(n,4) > 0 -/
noncomputable def lemma_w16_lah_k4_pos_spec : Prop :=
  ∀ n : ℕ, 4 ≤ n → 0 < ((Nat.choose (n - 1) (4 - 1)) : ℝ) * ((Nat.factorial n) : ℝ) / ((Nat.factorial 4) : ℝ)

private theorem lah_four_ge_one (n : ℕ) (hn : 4 ≤ n) :
    1 ≤ (Nat.choose (n - 1) (4 - 1) : ℝ) * (n.factorial : ℝ) / (Nat.factorial 4 : ℝ) := by
  have hchoose : (1 : ℝ) ≤ (Nat.choose (n - 1) (4 - 1) : ℝ) := by
    have h : 1 ≤ Nat.choose (n - 1) (4 - 1) :=
      Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    exact_mod_cast h
  have hfact : (Nat.factorial 4 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.factorial_le hn
  apply (le_div_iff₀ (by norm_num [Nat.factorial])).2
  exact mul_le_mul hchoose hfact (by positivity) (by positivity)

theorem target_lemma : lemma_w16_lah_k4_pos_spec := by
  intro n hn
  exact lt_of_lt_of_le (by norm_num) (lah_four_ge_one n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
