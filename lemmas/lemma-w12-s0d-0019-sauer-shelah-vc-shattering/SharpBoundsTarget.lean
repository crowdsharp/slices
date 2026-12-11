/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0019_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0019_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0019-sauer-shelah-vc-shattering`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0019-sauer-shelah-vc-shattering/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0019-sauer-shelah-vc-shattering`) feeding `summit-sauer-shelah-vc-shattering` (Sauer–Shelah–Vapnik–Chervonenkis Shattering Growth Theorem (|F| ≤ ∑_{k≤d} C(n, k))):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (20/22, 2/22)) -/
def w12_s0d_0019_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((20 : ℝ) / (22 : ℝ)) * (u i) ^ 2 + ((2 : ℝ) / (22 : ℝ)) * (v i) ^ 2 -
      (((20 : ℝ) / (22 : ℝ)) * u i + ((2 : ℝ) / (22 : ℝ)) * v i) ^ 2)) =
      ((40 : ℝ) / (484 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0019_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
