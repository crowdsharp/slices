/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0319_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0319_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0319-homotopy-spheres-stable-stems`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0319-homotopy-spheres-stable-stems/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0319-homotopy-spheres-stable-stems`) feeding `summit-homotopy-spheres-stable-stems` (Hopf Fibration & Stable Homotopy Groups of Spheres (π₁ˢ..π₈ˢ) Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (19, 9)) -/
def w11_s0c_0319_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (19 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (28 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (171 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0319_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
