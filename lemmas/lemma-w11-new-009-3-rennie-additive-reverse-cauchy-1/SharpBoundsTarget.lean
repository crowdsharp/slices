/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_009_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_009_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-009-3-rennie-additive-reverse-cauchy-1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-009-3-rennie-additive-reverse-cauchy-1/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-009-3-rennie-additive-reverse-cauchy-1`) feeding `summit-w11-rennie-additive-reverse-cauchy-1-10` (Rennie All-n Additive Reverse Cauchy–Schwarz Inequality on Spectrum [1, 10]):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (37, 10)) -/
def w11_new_009_3_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (37 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (10 : ℝ) * eR i) →
    (47 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (370 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_009_3_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
