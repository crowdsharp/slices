/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1141_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1141_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1141-robertson-seymour-graph-minor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1141-robertson-seymour-graph-minor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1141-robertson-seymour-graph-minor`) feeding `summit-robertson-seymour-graph-minor` (Robertson–Seymour Graph Minor Well-Quasi-Ordering Theorem):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 32, Multiplier m = 13) -/
def w9_s0_1141_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((32 : ℝ) * d i + (13 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((32 : ℝ) * d i + (13 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1141_spec := by
  intro n d
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => 32 * d i + 13)
  simpa using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
