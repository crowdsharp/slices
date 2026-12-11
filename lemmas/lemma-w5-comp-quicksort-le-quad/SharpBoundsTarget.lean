/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w5_comp_quicksort_le_quad/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Randomized Quicksort Expected Comparisons Strictly Below n² for n ≥ 3. -/
noncomputable def lemma_w5_comp_quicksort_le_quad_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 2 * ((n : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - 4 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2

private theorem sum_le_index (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have h₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (div_le_one (lt_of_lt_of_le zero_lt_one h₁)).mpr h₁
    _ = (n : ℝ) := by simp [Nat.card_Icc]

theorem target_lemma : lemma_w5_comp_quicksort_le_quad_spec := by
  intro n _
  have hpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left (sum_le_index n)
    (show (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) by linarith)
  nlinarith only [hmul, hpos]

#print axioms target_lemma

end CrowdSharp.Lemmas
