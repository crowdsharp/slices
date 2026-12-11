/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w12_trinomial_ge_binom/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Balanced Trinomial Dominates Central Binomial. -/
noncomputable def lemma_w12_trinomial_ge_binom_spec : Prop :=
  ∀ n : ℕ, Nat.choose (2 * n) n ≤ Nat.choose (3 * n) n * Nat.choose (2 * n) n

theorem target_lemma : lemma_w12_trinomial_ge_binom_spec := by
  intro n
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))

#print axioms target_lemma

end CrowdSharp.Lemmas
