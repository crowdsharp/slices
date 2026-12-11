/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_qm_am_equality_constant_vec_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_qm_am_equality_constant_vec_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-qm-am-equality-constant-vec`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-qm-am-equality-constant-vec/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — QM = AM Equality Witness on Constant Vectors x_i = c (`lemma-w6-qm-am-equality-constant-vec`):
    Verifies tightness of QM ≥ AM on every constant vector. -/
def lemma_w6_qm_am_equality_constant_vec_spec : Prop :=
  ∀ (n : ℕ) (c : ℝ), (∑ _ : Fin n, c) ^ 2 = (n : ℝ) * (∑ _ : Fin n, c ^ 2)



theorem target_lemma : lemma_w6_qm_am_equality_constant_vec_spec  := by
  intro n c
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
