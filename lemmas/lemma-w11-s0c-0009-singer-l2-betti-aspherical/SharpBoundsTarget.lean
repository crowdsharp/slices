/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0009_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0009_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0009-singer-l2-betti-aspherical`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0009-singer-l2-betti-aspherical/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0009-singer-l2-betti-aspherical`) feeding `summit-singer-l2-betti-aspherical` (Singer's Conjecture on L²-Betti Numbers of Closed Aspherical Manifolds):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (10, 2)) -/
def w11_s0c_0009_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (10 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (12 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (20 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0009_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
