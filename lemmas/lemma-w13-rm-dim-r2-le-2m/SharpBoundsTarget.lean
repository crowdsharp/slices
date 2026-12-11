/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_rm_dim_r2_le_2m/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- dim RM(2, m) ≤ 2^m -/
noncomputable def lemma_w13_rm_dim_r2_le_2m_spec : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) ≤ (2 : ℝ) ^ n

private theorem partial_choose (n : ℕ) :
    (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) =
      1 + (n : ℝ) + (Nat.choose n 2 : ℝ) := by
  simp [Finset.sum_range_succ]
theorem target_lemma : lemma_w13_rm_dim_r2_le_2m_spec := by
  intro n
  by_cases hn : 2 ≤ n
  · have hj : (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => by positivity)
  · have hs : n = 0 ∨ n = 1 := by omega
    rcases hs with rfl | rfl <;> rw [partial_choose] <;> norm_num [Nat.choose]

#print axioms target_lemma

end CrowdSharp.Lemmas
