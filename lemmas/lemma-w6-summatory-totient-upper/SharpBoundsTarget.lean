/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w6_summatory_totient_upper/ -/

import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Summatory Totient Quadratic Upper Bound Φ(N) ≤ N(N+1)/2. -/
noncomputable def lemma_w6_summatory_totient_upper_spec : Prop :=
  ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, Nat.totient n ≤ N * (N + 1) / 2

theorem target_lemma : lemma_w6_summatory_totient_upper_spec := by
  intro N
  have h : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, n := Finset.sum_le_sum fun n _ => Nat.totient_le n
    _ ≤ ∑ n ∈ Finset.range (N + 1), n :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simpa [Nat.mul_comm] using Finset.sum_range_id (N + 1)

#print axioms target_lemma

end CrowdSharp.Lemmas
