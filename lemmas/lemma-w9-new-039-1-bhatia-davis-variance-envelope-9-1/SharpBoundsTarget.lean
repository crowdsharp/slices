/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_039_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_039_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-039-1-bhatia-davis-variance-envelope-9-1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-039-1-bhatia-davis-variance-envelope-9-1/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-039-1-bhatia-davis-variance-envelope-9-1`) feeding `summit-w9-bhatia-davis-variance-envelope-9-19` (Bhatia–Davis All-n Exact Mean-Zero Variance Envelope on Asymmetric Support [−9, 19]):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 10/2) -/
def w9_new_039_1_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((10 : ℝ) / (2 : ℝ))) ^ 2)

theorem target_lemma : w9_new_039_1_spec := by
  intro n w x _ hw
  let μ := ∑ i, w i * x i
  have h (t : ℝ) : (∑ i, w i * (x i - t) ^ 2) =
      (∑ i, w i * x i ^ 2) - 2 * t * μ + t ^ 2 := by
    calc
      _ = ∑ i, (w i * x i ^ 2 - (2 * t) * (w i * x i) + w i * t ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, μ]
  change (∑ i, w i * (x i - μ) ^ 2) ≤ ∑ i, w i * (x i - 10 / 2) ^ 2
  rw [h μ, h (10 / 2)]
  nlinarith [sq_nonneg (μ - 10 / 2)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
