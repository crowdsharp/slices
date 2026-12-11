/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_dyadic_partial_sum_lt_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_dyadic_partial_sum_lt_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-dyadic-partial-sum-lt-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-dyadic-partial-sum-lt-2/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Strict Dyadic Ceiling: ∀ n ∈ ℕ, ∑_{k=0}^n (1/2)^k = 2 − (1/2)^n < 2 (`lemma-w6-dyadic-partial-sum-lt-2`):
    Specializes the geometric series identity to r = 1/2, certifying the strict Zeno ceiling 2. -/
def lemma_w6_dyadic_partial_sum_lt_2_spec : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k) = 2 - ((1 : ℝ) / 2) ^ n

private theorem dyadic_partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k) = 2 - ((1 : ℝ) / 2) ^ n := by
  have h := geom_sum_mul_neg ((1 : ℝ) / 2) (n + 1)
  rw [pow_succ] at h
  linarith

theorem target_lemma : lemma_w6_dyadic_partial_sum_lt_2_spec  := by
  exact dyadic_partial_sum

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
