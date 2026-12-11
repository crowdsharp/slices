/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w12_divisor_sq_ge_linear/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Squared Divisor Sum Dominates Linear ∑ d(n)² ≥ ∑ d(n). -/
noncomputable def lemma_w12_divisor_sq_ge_linear_spec : Prop :=
  ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (Nat.divisors n).card ≤ ∑ n ∈ Finset.Icc 1 N, (Nat.divisors n).card ^ 2

theorem target_lemma : lemma_w12_divisor_sq_ge_linear_spec := by
  intro N
  apply Finset.sum_le_sum
  intro n hn'
  have hn : n ≠ 0 := by have := (Finset.mem_Icc.mp hn').1; omega
  have hc : 0 < (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  rw [pow_two]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Nat.divisors n).card (show 1 ≤ (Nat.divisors n).card by omega)

#print axioms target_lemma

end CrowdSharp.Lemmas
