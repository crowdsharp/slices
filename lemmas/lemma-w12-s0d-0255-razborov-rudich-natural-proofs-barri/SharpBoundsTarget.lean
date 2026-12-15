/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0255_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0255_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0255-razborov-rudich-natural-proofs-barri`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0255-razborov-rudich-natural-proofs-barri/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0255-razborov-rudich-natural-proofs-barri`) feeding `summit-razborov-rudich-natural-proofs-barrier` (Razborov–Rudich Natural Proofs Barrier & Exact Depth-2 Parity CNF Size 2^{n−1}):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (10/18, 8/18)) -/
def w12_s0d_0255_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((10 : ℝ) / (18 : ℝ)) * (u i) ^ 2 + ((8 : ℝ) / (18 : ℝ)) * (v i) ^ 2 -
      (((10 : ℝ) / (18 : ℝ)) * u i + ((8 : ℝ) / (18 : ℝ)) * v i) ^ 2)) =
      ((80 : ℝ) / (324 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0255_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
