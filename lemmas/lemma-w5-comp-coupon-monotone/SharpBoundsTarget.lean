/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w5_comp_coupon_monotone/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Coupon Collector Expected Draws Strictly Increase With n. -/
noncomputable def lemma_w5_comp_coupon_monotone_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) < ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ)

private theorem harmonic_step (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ)) =
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    intro h
    have := (Finset.mem_Icc.mp h).2
    omega
  rw [hset, Finset.sum_insert hnot]

theorem target_lemma : lemma_w5_comp_coupon_monotone_spec := by
  intro n _
  have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
  have hcast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hlt : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) <
      ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) := by
    rw [harmonic_step n]
    exact lt_add_of_pos_left _ (one_div_pos.mpr hpos)
  exact (mul_le_mul_of_nonneg_right hcast hsum).trans_lt (mul_lt_mul_of_pos_left hlt hpos)

#print axioms target_lemma

end CrowdSharp.Lemmas
