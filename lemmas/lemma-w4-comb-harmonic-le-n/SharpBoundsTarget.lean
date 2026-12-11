/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w4_comb_harmonic_le_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Trivial Harmonic Upper Bound H_n ≤ n for All n. -/
noncomputable def lemma_w4_comb_harmonic_le_n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ (n : ℝ)

theorem target_lemma : lemma_w4_comb_harmonic_le_n_spec := by
  intro n
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have h₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (div_le_one (lt_of_lt_of_le zero_lt_one h₁)).mpr h₁
    _ = (n : ℝ) := by simp [Nat.card_Icc]

#print axioms target_lemma

end CrowdSharp.Lemmas
