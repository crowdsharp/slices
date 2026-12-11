/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0269_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0269_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0269-univalent-koebe-gamma`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0269-univalent-koebe-gamma/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0269-univalent-koebe-gamma`) feeding `summit-univalent-koebe-gamma` (Univalent Distortion, Joukowsky & Euler Gamma–Beta Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (12, 8)) -/
def w11_s0c_0269_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (12 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (20 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (96 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0269_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
