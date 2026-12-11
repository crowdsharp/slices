/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w5_comp_coupon_ge_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Coupon Collector Requires at Least n Draws on Average: n·H_n ≥ n. -/
noncomputable def lemma_w5_comp_coupon_ge_n_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

theorem target_lemma : lemma_w5_comp_coupon_ge_n_spec := by
  intro n hn
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hsum : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    calc
      _ = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ => (1 : ℝ) / (i : ℝ)) (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i)) hmem
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)

#print axioms target_lemma

end CrowdSharp.Lemmas
