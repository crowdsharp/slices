/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_weighted_sq_binom_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Weighted Squared-Binomial Positivity ∑ k C(n,k)² ≥ 1. -/
noncomputable def lemma_w9_weighted_sq_binom_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ∑ k ∈ Finset.range (n + 1), k * (Nat.choose n k) ^ 2

theorem target_lemma : lemma_w9_weighted_sq_binom_pos_spec := by
  intro n hn
  have h := Finset.single_le_sum (f := fun k : ℕ => k * (Nat.choose n k) ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  simp only [Nat.choose_one_right, one_mul] at h
  exact (Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) _)).trans h

#print axioms target_lemma

end CrowdSharp.Lemmas
