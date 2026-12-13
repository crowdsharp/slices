import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_036_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_036_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-036-3-chebyshev-two-step-krylov-accele`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-036-3-chebyshev-two-step-krylov-accele/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-036-3-chebyshev-two-step-krylov-accele`) feeding `summit-w11-chebyshev-two-step-krylov-acceleration-cond-7` (Two-Step Chebyshev–Krylov Residual Contraction Theorem on Spectrum [1, 7]):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (32, 12)) -/
def w11_new_036_3_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (32 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (12 : ℝ) * eR i) →
    (44 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (384 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_036_3_spec := by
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
