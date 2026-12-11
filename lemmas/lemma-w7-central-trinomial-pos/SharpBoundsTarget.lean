/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_central_trinomial_pos/ -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- Central Trinomial Positivity T_n ≥ 1. -/
noncomputable def lemma_w7_central_trinomial_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * Nat.choose (2 * k) k

theorem target_lemma : lemma_w7_central_trinomial_pos_spec := by
  intro n
  have h := Finset.single_le_sum
    (f := fun k : ℕ => Nat.choose n (2 * k) * Nat.choose (2 * k) k)
    (fun k _ => Nat.zero_le (Nat.choose n (2 * k) * Nat.choose (2 * k) k))
    (Finset.mem_range.mpr (Nat.zero_lt_succ (n / 2)))
  simpa using h

#print axioms target_lemma

end CrowdSharp.Lemmas
