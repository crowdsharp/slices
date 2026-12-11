/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_eta5_alt_le_1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- η_5(n) ≤ 1 -/
noncomputable def lemma_w16_eta5_alt_le_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ 5) ≤ 1

private noncomputable def altTerm (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 5

private theorem altTerm_odd (m : ℕ) :
    altTerm (2 * m + 1) = -(1 / (((2 * m + 1 : ℕ) : ℝ) + 1) ^ 5) := by
  unfold altTerm
  simp [pow_succ, pow_mul, neg_div]

private theorem altTerm_even (m : ℕ) :
    altTerm (2 * m) = 1 / (((2 * m : ℕ) : ℝ) + 1) ^ 5 := by
  unfold altTerm
  simp [pow_mul]

private theorem odd_partial_sum (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), altTerm k ≤ 1 := by
  induction m with
  | zero => norm_num [altTerm, Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [altTerm_odd, show (2 * m + 1) + 1 = 2 * (m + 1) by omega, altTerm_even]
    have hdenom :
        ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ ((2 * (m + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) < (((2 * m + 1 : ℕ) : ℝ) + 1) ^ 5)
      (pow_le_pow_left₀ (by positivity) hdenom 5)
    linarith

theorem target_lemma : lemma_w16_eta5_alt_le_1_spec := by
  intro n hn
  have hIcc : Finset.Icc 1 n = (Finset.range n).image Nat.succ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hk
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hIcc, Finset.sum_image Nat.succ_injective.injOn]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  change ∑ k ∈ Finset.range n, altTerm k ≤ 1
  by_cases h : n % 2 = 0
  · have hn' : n = (2 * (n / 2 - 1) + 1) + 1 := by omega
    conv_lhs => rw [hn', Finset.sum_range_succ]
    have hu := odd_partial_sum (n / 2 - 1)
    have ht : altTerm (2 * (n / 2 - 1) + 1) ≤ 0 := by
      rw [altTerm_odd, neg_nonpos]
      positivity
    linarith
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    exact hn'.symm ▸ odd_partial_sum (n / 2)

#print axioms target_lemma

end CrowdSharp.Lemmas
