/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_eta3_alt_le_1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- @donor: alternating-zeta-prefix-ceiling | Upper bound for finite alternating reciprocal-power sums -/
namespace CrowdSharp.Lemmas

private noncomputable def altTerm (s k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ s

private theorem altTerm_odd (s m : ℕ) :
    altTerm s (2 * m + 1) = -(1 / (((2 * m + 1 : ℕ) : ℝ) + 1) ^ s) := by
  simp [altTerm, pow_succ, pow_mul, neg_div]

private theorem altTerm_even (s m : ℕ) :
    altTerm s (2 * m) = 1 / (((2 * m : ℕ) : ℝ) + 1) ^ s := by
  simp [altTerm, pow_mul]

private theorem odd_partial_sum (s m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), altTerm s k ≤ 1 := by
  induction m with
  | zero => norm_num [altTerm, Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [altTerm_odd s, show (2 * m + 1) + 1 = 2 * (m + 1) by omega, altTerm_even s]
    have hdenom :
        ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ ((2 * (m + 1) : ℕ) : ℝ) + 1 :=
      add_le_add (Nat.cast_le.mpr (show 2 * m + 1 ≤ 2 * (m + 1) by omega)) (le_refl (1 : ℝ))
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) < (((2 * m + 1 : ℕ) : ℝ) + 1) ^ s)
      (pow_le_pow_left₀ (by positivity) hdenom s)
    linarith

theorem alternating_zeta_prefix_le_one (s n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ s) ≤ 1 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  change ∑ k ∈ Finset.range n, altTerm s k ≤ 1
  by_cases h : n % 2 = 0
  · have hn' : n = (2 * (n / 2 - 1) + 1) + 1 := by omega
    conv_lhs => rw [hn', Finset.sum_range_succ]
    have hu := odd_partial_sum s (n / 2 - 1)
    have ht : altTerm s (2 * (n / 2 - 1) + 1) ≤ 0 := by
      rw [altTerm_odd s, neg_nonpos]
      positivity
    linarith
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    exact hn'.symm ▸ odd_partial_sum s (n / 2)

example : ∑ k ∈ Finset.Icc (1 : ℕ) 3, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ 2) ≤ 1 :=
  alternating_zeta_prefix_le_one 2 3 (by decide)

end CrowdSharp.Lemmas
/- @end_donor -/

namespace CrowdSharp.Lemmas

/-- η_3(n) ≤ 1 -/
noncomputable def lemma_w16_eta3_alt_le_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ 3) ≤ 1

theorem target_lemma : lemma_w16_eta3_alt_le_1_spec := alternating_zeta_prefix_le_one 3

#print axioms target_lemma

end CrowdSharp.Lemmas
