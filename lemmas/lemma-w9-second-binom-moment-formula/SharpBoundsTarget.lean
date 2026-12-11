/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_second_binom_moment_formula/ -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Second Binomial Moment Identity ∑ k² C(n,k) = n(n+1)2^{n-2}. -/
noncomputable def lemma_w9_second_binom_moment_formula_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.range (n + 1), k ^ 2 * Nat.choose n k = n * (n + 1) * 2 ^ (n - 2)

theorem target_lemma : lemma_w9_second_binom_moment_formula_spec := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ', show (0 : ℕ) ^ 2 = 0 by decide, zero_mul, add_zero]
  calc
    _ = ∑ k ∈ Finset.range (m + 2),
        (m + 2) * (k * Nat.choose (m + 1) k + Nat.choose (m + 1) k) := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = (k + 1) * (Nat.choose (m + 2) (k + 1) * (k + 1)) := by ring
        _ = _ := by
          rw [← Nat.add_one_mul_choose_eq (m + 1) k]
          ring
    _ = (m + 2) * ((m + 1) * 2 ^ m + 2 ^ (m + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [show m + 2 = (m + 1) + 1 by omega,
        Nat.sum_range_mul_choose, Nat.sum_range_choose]
      simp
    _ = _ := by
      rw [pow_succ, Nat.add_sub_cancel]
      ring

#print axioms target_lemma

end CrowdSharp.Lemmas
