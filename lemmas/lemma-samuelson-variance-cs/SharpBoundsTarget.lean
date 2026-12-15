/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_samuelson_variance_cs_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_samuelson_variance_cs_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-samuelson-variance-cs`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-samuelson-variance-cs/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Samuelson Cauchy–Schwarz Variance Bound: (x_0 - μ)² ≤ (n - 1) σ² -/
noncomputable def lemma_samuelson_variance_cs_spec : Prop :=
  ∀ (n : ℕ) (y : Fin (n + 1) → ℝ),
    (∑ i : Fin (n + 1), y i) = 0 →
    (y 0) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (y i.succ) ^ 2

theorem target_lemma : lemma_samuelson_variance_cs_spec := by
  intro n y h
  rw [Fin.sum_univ_succ] at h
  have hzero : y 0 = -(∑ i : Fin n, y i.succ) := by linarith
  simpa [hzero] using (sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := fun i : Fin n => y i.succ))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
