/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_pow6_le_pow/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Sum ≤ (2^6)^n -/
noncomputable def lemma_w16_binom_pow6_le_pow_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (((Nat.choose n k) : ℝ) ^ 6) ≤ ((2 : ℝ) ^ 6) ^ n

theorem target_lemma : lemma_w16_binom_pow6_le_pow_spec := by
  intro n
  have hsum : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ n) ^ 5 * (Nat.choose n k : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have hck : (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.choose_le_two_pow n k
      rw [show (6 : ℕ) = 5 + 1 by decide, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hck 5) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, hsum, ← pow_succ]
      simp only [← pow_mul]
      congr 1
      omega

#print axioms target_lemma

end CrowdSharp.Lemmas
