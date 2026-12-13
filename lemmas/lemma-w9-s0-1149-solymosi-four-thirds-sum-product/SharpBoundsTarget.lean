/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1149_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1149_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1149-solymosi-four-thirds-sum-product`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1149-solymosi-four-thirds-sum-product/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1149-solymosi-four-thirds-sum-product`) feeding `summit-solymosi-four-thirds-sum-product` (Solymosi's 4/3 Sum-Product Theorem (Multiplicative Energy Geometry in ℝ²)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 3, Multiplier m = 14) -/
def w9_s0_1149_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((3 : ℝ) * d i + (14 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((3 : ℝ) * d i + (14 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1149_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => (3 : ℝ) * d i + 14)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
