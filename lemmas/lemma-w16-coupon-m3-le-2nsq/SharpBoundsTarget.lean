/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_coupon_m3_le_2nsq/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CrowdSharp.Lemmas

/-- n² H_n^(3) ≤ 2n² -/
noncomputable def lemma_w16_coupon_m3_le_2nsq_spec : Prop :=
  ∀ n : ℕ, ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 * ((n : ℝ) ^ 2)

private theorem partial_sum_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3)) ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp <;> norm_num
  | succ n hn ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hs, Finset.sum_insert hnot, Nat.cast_add, Nat.cast_one]
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnext : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hprod : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := mul_pos hpos hnext
    have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith)
      (show 2 ≤ 3 by decide)
    have hmul : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hterm : (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤
        1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) hprod (hmul.trans hpow)
    have heq : (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) + (2 - 1 / (n : ℝ)) =
        2 - 1 / ((n : ℝ) + 1) := by
      field_simp [ne_of_gt hpos, ne_of_gt hnext]
      <;> ring
    linarith

theorem target_lemma : lemma_w16_coupon_m3_le_2nsq_spec := by
  intro n
  have hsum : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3)) ≤ 2 := by
    by_cases hn : 1 ≤ n
    · exact (partial_sum_le n hn).trans (sub_le_self _ (by positivity))
    · have hz : n = 0 := by omega
      subst n
      norm_num
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hsum (sq_nonneg (n : ℝ))

#print axioms target_lemma

end CrowdSharp.Lemmas
