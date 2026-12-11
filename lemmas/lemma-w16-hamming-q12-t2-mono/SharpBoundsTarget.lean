/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hamming_q12_t2_mono/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- V_12(n,2) Monotonicity -/
noncomputable def lemma_w16_hamming_q12_t2_mono_spec : Prop :=
  ∀ n : ℕ, (1 + (11 : ℝ) * (n : ℝ) + ((11 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ)) ≤ (1 + (11 : ℝ) * ((n + 1 : ℕ) : ℝ) + ((11 : ℝ) ^ 2) * ((Nat.choose (n + 1) 2) : ℝ))

theorem target_lemma : lemma_w16_hamming_q12_t2_mono_spec := by
  intro n
  have hc : (Nat.choose n 2 : ℝ) ≤ (Nat.choose (n + 1) 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ n)
  push_cast
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
