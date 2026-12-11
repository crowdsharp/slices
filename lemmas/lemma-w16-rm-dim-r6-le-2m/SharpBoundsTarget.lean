/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_rm_dim_r6_le_2m/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- dim RM(6,m) ≤ 2^m -/
noncomputable def lemma_w16_rm_dim_r6_le_2m_spec : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (6 + 1), ((Nat.choose n i) : ℝ)) ≤ (2 : ℝ) ^ n

theorem target_lemma : lemma_w16_rm_dim_r6_le_2m_spec := by
  intro n
  have h : (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← h]
  by_cases hn : 6 ≤ n
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => by positivity)
  · refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).ge
    intro i _ hi
    have hni : n < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero]

#print axioms target_lemma

end CrowdSharp.Lemmas
