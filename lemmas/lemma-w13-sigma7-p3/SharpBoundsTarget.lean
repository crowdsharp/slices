/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_sigma7_p3/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- σ_7(3) = 1 + 3^7 -/
noncomputable def lemma_w13_sigma7_p3_spec : Prop :=
  ∑ d ∈ Nat.divisors 3, (d : ℝ) ^ 7 = 1 + (3 : ℝ) ^ 7

theorem target_lemma : lemma_w13_sigma7_p3_spec := by
  unfold lemma_w13_sigma7_p3_spec
  have h : (∑ d ∈ Nat.divisors 3, d ^ 7) = 2188 := by
    decide
  have hr : (∑ d ∈ Nat.divisors 3, (d : ℝ) ^ 7) = 2188 := by
    exact_mod_cast h
  rw [hr] <;> norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
