/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w11_franel_le_8n/ -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Franel Number Exponential Ceiling a_n ≤ 8^n. -/
noncomputable def lemma_w11_franel_le_8n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 3 ≤ 8 ^ n

theorem target_lemma : lemma_w11_franel_le_8n_spec := by
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ n) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [pow_succ, Nat.mul_comm (n.choose k ^ 2)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow n k) 2)
    _ = ((2 : ℕ) ^ n) ^ 3 := by rw [← Finset.sum_mul, Nat.sum_range_choose]; ring
    _ = ((2 : ℕ) ^ 3) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3]

#print axioms target_lemma

end CrowdSharp.Lemmas
