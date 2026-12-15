/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_frob_inner_cs_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_frob_inner_cs_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-frob-inner-cs`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-frob-inner-cs/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Frobenius Row–Column Cauchy–Schwarz Step -/
noncomputable def lemma_frob_inner_cs_spec : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
    ((A * B) i j) ^ 2 ≤ (∑ k : Fin n, (A i k) ^ 2) * (∑ k : Fin n, (B k j) ^ 2)

theorem target_lemma : lemma_frob_inner_cs_spec := by
  intro n A B i j
  rw [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
