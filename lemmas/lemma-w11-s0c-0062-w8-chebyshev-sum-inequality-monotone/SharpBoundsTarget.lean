import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0062_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0062_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0062-w8-chebyshev-sum-inequality-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0062-w8-chebyshev-sum-inequality-monotone/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0062-w8-chebyshev-sum-inequality-monotone`) feeding `summit-w8-chebyshev-sum-inequality-monotone` (Chebyshev's Monotone Sum Inequality (n ∑ a_i b_i ≥ (∑ a_i)(∑ b_i) for Equally Ordered Sequences)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (20, 3)) -/
def w11_s0c_0062_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (20 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (3 : ℝ) * eR i) →
    (23 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (60 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0062_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hr⟩ := h i
  linarith [hl,hr]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
