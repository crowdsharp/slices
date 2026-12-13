import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0267_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0267_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0267-entire-functions-euler-trig`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0267-entire-functions-euler-trig/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0267-entire-functions-euler-trig`) feeding `summit-entire-functions-euler-trig` (Entire Functions & Complex Trigonometry Summit (Euler, Strip Growth & Hyperbolic Identities)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (10, 8)) -/
def w11_s0c_0267_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (10 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (18 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (80 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0267_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨hl, hr⟩ := h i
  linarith only [hl, hr]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
