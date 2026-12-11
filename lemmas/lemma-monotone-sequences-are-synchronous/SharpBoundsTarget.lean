/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_monotone_sequences_are_synchronous_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_monotone_sequences_are_synchronous_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-monotone-sequences-are-synchronous`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-monotone-sequences-are-synchronous/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Co-Monotone Synchrony Lemma (Monotone a ∧ Monotone b ⟹ (a_i − a_j)(b_i − b_j) ≥ 0 ∀ i, j) (`lemma-monotone-sequences-are-synchronous`): Proves by trichotomy on Fin n that any two nondecreasing sequences satisfy (a_i − a_j)(b_i − b_j) ≥ 0 for all pairs (i, j). -/
def lemma_monotone_sequences_are_synchronous_spec : Prop :=
  ∀ {n : ℕ} (a b : Fin n → ℝ),
    Monotone a → Monotone b → ∀ i j : Fin n, 0 ≤ (a i - a j) * (b i - b j)


theorem target_lemma : lemma_monotone_sequences_are_synchronous_spec := by
  intro n a b ha hb i j
  rcases le_total i j with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
  · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))

#print axioms target_lemma

end CrowdSharp.Lemmas
