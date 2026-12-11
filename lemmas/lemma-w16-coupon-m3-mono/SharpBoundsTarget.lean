/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_coupon_m3_mono/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- n² H_n^(3) Monotonicity -/
noncomputable def lemma_w16_coupon_m3_mono_spec : Prop :=
  ∀ n : ℕ, ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 3)

theorem target_lemma : lemma_w16_coupon_m3_mono_spec := by
  intro n
  have hs : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3)) ≤
      ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 3) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
    intro k hk
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn _) hs
    (Finset.sum_nonneg (fun k _ => by positivity)) (sq_nonneg _)

#print axioms target_lemma

end CrowdSharp.Lemmas
