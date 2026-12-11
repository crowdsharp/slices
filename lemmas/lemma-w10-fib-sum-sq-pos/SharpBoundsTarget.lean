/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_fib_sum_sq_pos/ -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Fibonacci Sum of Squares Positivity ∑ F_k² ≥ 1. -/
noncomputable def lemma_w10_fib_sum_sq_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ∑ k ∈ Finset.Icc 1 n, (Nat.fib k) ^ 2

theorem target_lemma : lemma_w10_fib_sum_sq_pos_spec := by
  intro n hn
  have h := Finset.single_le_sum (f := fun k : ℕ => (Nat.fib k) ^ 2)
    (fun k _ => Nat.zero_le ((Nat.fib k) ^ 2))
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa using h

#print axioms target_lemma

end CrowdSharp.Lemmas
