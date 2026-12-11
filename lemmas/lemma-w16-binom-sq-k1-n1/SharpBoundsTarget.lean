/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_sq_k1_n1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Sum n=1 = 1 -/
noncomputable def lemma_w16_binom_sq_k1_n1_spec : Prop :=
  ∑ k ∈ Finset.range 2, ((k : ℝ) ^ 1) * (((Nat.choose 1 k) : ℝ) ^ 2) = 1

theorem target_lemma : lemma_w16_binom_sq_k1_n1_spec := by
  unfold lemma_w16_binom_sq_k1_n1_spec
  have h : (∑ k ∈ Finset.range (1 + 1), k ^ 1 * (Nat.choose 1 k) ^ 2) = 1 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact_mod_cast h

#print axioms target_lemma

end CrowdSharp.Lemmas
