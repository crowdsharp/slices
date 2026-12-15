import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0311_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0311_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0311-kelly-markowitz-risk-measures`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0311-kelly-markowitz-risk-measures/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0311-kelly-markowitz-risk-measures`) feeding `summit-kelly-markowitz-risk-measures` (Kelly Growth, Markowitz, Merton Portfolio & Risk Measures Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (11, 9)) -/
def w11_s0c_0311_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (11 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (20 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (99 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0311_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hl := (h i).1
  have hr := (h i).2
  linarith only [hl, hr]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
