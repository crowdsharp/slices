/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_hamming_q4_t3_n3/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- V_4(3,3) = 4^3 -/
noncomputable def lemma_w16_hamming_q4_t3_n3_spec : Prop :=
  1 + (3 : ℝ) * 3 + ((3 : ℝ) ^ 2) * ((Nat.choose 3 2) : ℝ) + ((3 : ℝ) ^ 3) * ((Nat.choose 3 3) : ℝ) = (4 : ℝ) ^ 3

theorem target_lemma : lemma_w16_hamming_q4_t3_n3_spec := by
  unfold lemma_w16_hamming_q4_t3_n3_spec
  rw [show Nat.choose 3 2 = 3 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl,
    show Nat.choose 3 3 = 1 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
