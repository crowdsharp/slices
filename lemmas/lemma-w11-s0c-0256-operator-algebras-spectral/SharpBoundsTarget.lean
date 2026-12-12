import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0256_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0256_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0256-operator-algebras-spectral`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0256-operator-algebras-spectral/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0256-operator-algebras-spectral`) feeding `summit-operator-algebras-spectral` (Operator Algebras & Spectral Bounds Summit (Frobenius, C*, Gershgorin & Schur Complement)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (42, 7)) -/
def w11_s0c_0256_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (42 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (49 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (294 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0256_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨hl, hr⟩ := h i
  linarith only [hl, hr]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
