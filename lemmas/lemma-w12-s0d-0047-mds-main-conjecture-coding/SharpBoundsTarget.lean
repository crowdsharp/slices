/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0047_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0047_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0047-mds-main-conjecture-coding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0047-mds-main-conjecture-coding/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0047-mds-main-conjecture-coding`) feeding `summit-mds-main-conjecture-coding` (Segre's MDS Main Conjecture for Maximum Distance Separable Linear Codes over Odd 𝔽_q):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (7/10, 3/10)) -/
def w12_s0d_0047_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((7 : ℝ) / (10 : ℝ)) * (u i) ^ 2 + ((3 : ℝ) / (10 : ℝ)) * (v i) ^ 2 -
      (((7 : ℝ) / (10 : ℝ)) * u i + ((3 : ℝ) / (10 : ℝ)) * v i) ^ 2)) =
      ((21 : ℝ) / (100 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0047_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
