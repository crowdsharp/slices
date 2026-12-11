/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hamming_q4_t3_ge_1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- V_4(n,3) ≥ 1 -/
noncomputable def lemma_w16_hamming_q4_t3_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (1 + (3 : ℝ) * (n : ℝ) + ((3 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((3 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ))

theorem target_lemma : lemma_w16_hamming_q4_t3_ge_1_spec := by
  intro n
  have h₁ : (0 : ℝ) ≤ n := by positivity
  have h₂ : (0 : ℝ) ≤ (Nat.choose n 2 : ℝ) := by positivity
  have h₃ : (0 : ℝ) ≤ (Nat.choose n 3 : ℝ) := by positivity
  nlinarith

#print axioms target_lemma

end CrowdSharp.Lemmas
