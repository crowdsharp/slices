/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0086_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0086_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0086-waring-goldbach`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0086-waring-goldbach/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0086-waring-goldbach`) feeding `summit-waring-goldbach` (Waring & Waring-Goldbach Optimal Power Sums):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (44, 3)) -/
def w11_s0c_0086_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (44 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (3 : ℝ) * eR i) →
    (47 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (132 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0086_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith [(h i).1, (h i).2]

#print axioms target_lemma

end CrowdSharp.Lemmas
