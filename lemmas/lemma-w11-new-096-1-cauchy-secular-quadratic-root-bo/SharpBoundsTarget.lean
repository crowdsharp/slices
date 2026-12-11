/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_096_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_096_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-096-1-cauchy-secular-quadratic-root-bo`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-096-1-cauchy-secular-quadratic-root-bo/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-096-1-cauchy-secular-quadratic-root-bo`) feeding `summit-w11-cauchy-secular-quadratic-root-bound-r7` (Cauchy–Descartes Exact Secular Root-Radius Envelope Theorem (Bound R* = 7)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (38, 16)) -/
def w11_new_096_1_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (38 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (16 : ℝ) * eR i) →
    (54 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (608 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_096_1_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
