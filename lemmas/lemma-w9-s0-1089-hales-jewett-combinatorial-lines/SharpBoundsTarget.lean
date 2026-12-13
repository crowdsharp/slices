/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1089_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1089_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1089-hales-jewett-combinatorial-lines`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1089-hales-jewett-combinatorial-lines/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1089-hales-jewett-combinatorial-lines`) feeding `summit-hales-jewett-combinatorial-lines` (Hales–Jewett Theorem (Monochromatic Combinatorial Lines in [t]^N for All t, r ≥ 1)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 17, Multiplier m = 12) -/
def w9_s0_1089_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((17 : ℝ) * d i + (12 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((17 : ℝ) * d i + (12 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1089_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => (17 : ℝ) * d i + 12)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
