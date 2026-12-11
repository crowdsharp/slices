/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_two_choices_double_exponential_decay/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Power-of-Two-Choices Quadratic Recurrence Closed Form (β₀ ≤ 1/2 & β_{i+1} ≤ β_i² ⟹ β_k ≤ (1/2)^{2^k}) (`lemma-two-choices-double-exponential-decay`): Proves by induction on k that squaring the occupancy tail fraction at each load layer produces double-exponential decay β_k ≤ 2^{−2^k}, crossing below 1/n in ⌈log₂ log₂ n⌉ + 1 layers. -/
def lemma_two_choices_double_exponential_decay_spec : Prop :=
  ∀ (β : ℕ → ℝ),
    (∀ i : ℕ, 0 ≤ β i) →
    β 0 ≤ 1 / 2 →
    (∀ i : ℕ, β (i + 1) ≤ (β i) ^ 2) →
    ∀ k : ℕ, β k ≤ (1 / 2 : ℝ) ^ (2 ^ k)

theorem target_lemma : lemma_two_choices_double_exponential_decay_spec := by
  intro β hb h₀ hStep k
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    refine (hStep k).trans ?_
    rw [pow_succ (2:ℕ) k,pow_mul]
    exact pow_le_pow_left₀ (hb k) ih _

#print axioms target_lemma

end CrowdSharp.Lemmas
