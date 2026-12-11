/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_mom6_le_2n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- M_6(n) ≤ n^6 2^n -/
noncomputable def lemma_w16_binom_mom6_le_2n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 6) * ((Nat.choose n k) : ℝ) ≤ ((n : ℝ) ^ 6) * (2 : ℝ) ^ n

theorem target_lemma : lemma_w16_binom_mom6_le_2n_spec := by
  intro n
  have h : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 6 * (Nat.choose n k : ℝ)) ≤
      ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ 6 * (Nat.choose n k : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by simpa using hk)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkn _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, h]

#print axioms target_lemma

end CrowdSharp.Lemmas
