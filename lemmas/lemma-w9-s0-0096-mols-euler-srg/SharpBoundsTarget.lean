/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0096_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0096_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0096-mols-euler-srg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0096-mols-euler-srg/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0096-mols-euler-srg`) feeding `summit-mols-euler-srg` (Mutually Orthogonal Latin Squares (Euler Disproof) & SRGs):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 23, Multiplier m = 4) -/
def w9_s0_0096_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((23 : ℝ) * d i + (4 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((23 : ℝ) * d i + (4 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0096_spec := by
  intro n d
  let x (i : Fin n) := (23 : ℝ) * d i + 4
  simpa [x, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
