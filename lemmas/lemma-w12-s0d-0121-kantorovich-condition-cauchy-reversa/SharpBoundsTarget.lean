/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0121_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0121_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0121-kantorovich-condition-cauchy-reversa`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0121-kantorovich-condition-cauchy-reversa/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0121-kantorovich-condition-cauchy-reversa`) feeding `summit-kantorovich-condition-cauchy-reversal` (Kantorovich Positive-Definite Condition-Number Reversed Cauchy–Schwarz Inequality):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (40, 4)) -/
def w12_s0d_0121_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((40 : ℝ) * u i + (4 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((40 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) =
      (3200 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (32 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0121_spec := by
  intro n u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
