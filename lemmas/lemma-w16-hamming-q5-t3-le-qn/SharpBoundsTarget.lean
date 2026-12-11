/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hamming_q5_t3_le_qn/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- V_5(n,3) ≤ 5^n -/
noncomputable def lemma_w16_hamming_q5_t3_le_qn_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (1 + (4 : ℝ) * (n : ℝ) + ((4 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((4 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ)) ≤ (5 : ℝ) ^ n

private theorem volume_eq_sum (n : ℕ) :
    1 + (4 : ℝ) * (n : ℝ) + (4 : ℝ) ^ 2 * (Nat.choose n 2 : ℝ) +
        (4 : ℝ) ^ 3 * (Nat.choose n 3 : ℝ) =
      ∑ i ∈ Finset.range (3 + 1), (4 : ℝ) ^ i * (Nat.choose n i : ℝ) := by
  simp [Finset.sum_range_succ]

theorem target_lemma : lemma_w16_hamming_q5_t3_le_qn_spec := by
  intro n hn
  rw [volume_eq_sum, show (5 : ℝ) = (4 : ℝ) + 1 by norm_num, add_pow]
  simp only [one_pow, mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => by positivity)

#print axioms target_lemma

end CrowdSharp.Lemmas
