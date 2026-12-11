/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0122_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0122_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0122-delsarte-linear-programming-code-bou`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0122-delsarte-linear-programming-code-bou/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0122-delsarte-linear-programming-code-bou`) feeding `summit-delsarte-linear-programming-code-bound` (Delsarte Krawtchouk Positive-Definite Linear-Programming Binary Code Upper Bound):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (41/45, 4/45)) -/
def w12_s0d_0122_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((41 : ℝ) / (45 : ℝ)) * (u i) ^ 2 + ((4 : ℝ) / (45 : ℝ)) * (v i) ^ 2 -
      (((41 : ℝ) / (45 : ℝ)) * u i + ((4 : ℝ) / (45 : ℝ)) * v i) ^ 2)) =
      ((164 : ℝ) / (2025 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0122_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
