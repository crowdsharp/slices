import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1197_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1197_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1197-w16-eta5-alt-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1197-w16-eta5-alt-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1197-w16-eta5-alt-mid`) feeding `summit-w16-eta5-alt-mid` (Dirichlet Eta η(5) Alternating Partial Sums Mid-Scale Envelope Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (37, 29)) -/
def w11_s0c_1197_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (37 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (29 : ℝ) * eR i) →
    (66 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (1073 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_1197_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hL,hR⟩ := h i
  linarith only [hL,hR]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
