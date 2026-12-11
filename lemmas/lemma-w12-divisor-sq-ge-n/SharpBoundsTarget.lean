/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w12_divisor_sq_ge_n/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Ramanujan–Wilson Sum Trivial Lower Bound ∑ d(n)² ≥ N. -/
noncomputable def lemma_w12_divisor_sq_ge_n_spec : Prop :=
  ∀ N : ℕ, N ≤ ∑ n ∈ Finset.Icc 1 N, (Nat.divisors n).card ^ 2

theorem target_lemma : lemma_w12_divisor_sq_ge_n_spec := by
  intro N
  calc
    N = ∑ _ ∈ Finset.Icc 1 N, (1 : ℕ) := by simp [Nat.card_Icc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn'
      have hn : n ≠ 0 := by have := (Finset.mem_Icc.mp hn').1; omega
      have hc : 0 < (Nat.divisors n).card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
      exact Nat.one_le_pow 2 _ hc

#print axioms target_lemma

end CrowdSharp.Lemmas
