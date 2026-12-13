/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1156_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1156_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1156-kelly-ulam-graph-reconstruction`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1156-kelly-ulam-graph-reconstruction/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1156-kelly-ulam-graph-reconstruction`) feeding `summit-kelly-ulam-graph-reconstruction` (Kelly–Ulam Graph Reconstruction Conjecture (Unique Determination From Vertex-Deleted Deck)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 10, Multiplier m = 14) -/
def w9_s0_1156_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((10 : ℝ) * d i + (14 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((10 : ℝ) * d i + (14 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1156_spec := by
  intro n d
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => 10 * d i + 14)
  simpa using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
