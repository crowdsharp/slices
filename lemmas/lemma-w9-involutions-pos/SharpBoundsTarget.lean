/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_involutions_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Involution Count Positivity I_n ≥ 1. -/
noncomputable def lemma_w9_involutions_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ∑ k ∈ Finset.range (n / 2 + 1), Nat.factorial n / (Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k)

theorem target_lemma : lemma_w9_involutions_pos_spec := by
  intro n
  have h := Finset.single_le_sum
    (f := fun k : ℕ => Nat.factorial n / (Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k))
    (fun k _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ (n / 2)))
  simpa [Nat.div_self (Nat.factorial_pos n)] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
