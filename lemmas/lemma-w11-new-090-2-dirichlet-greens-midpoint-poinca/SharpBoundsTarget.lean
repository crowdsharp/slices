import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_090_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_090_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-090-2-dirichlet-greens-midpoint-poinca`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-090-2-dirichlet-greens-midpoint-poinca/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-090-2-dirichlet-greens-midpoint-poinca`) feeding `summit-w11-dirichlet-greens-midpoint-poincare-n20` (Two-Endpoint Clamped Discrete Dirichlet Green's Midpoint Inequality (Mesh N = 20)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (21, 16)) -/
def w11_new_090_2_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (21 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (16 : ℝ) * eR i) →
    (37 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (336 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_090_2_spec := by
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
