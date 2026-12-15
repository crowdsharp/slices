import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-035-3-chebyshev-two-step-krylov-accele`) feeding `summit-w11-chebyshev-two-step-krylov-acceleration-cond-6` (Two-Step Chebyshev–Krylov Residual Contraction Theorem on Spectrum [1, 6]):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (29, 12)) -/
def w11_new_035_3_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (29 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (12 : ℝ) * eR i) →
    (41 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (348 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_035_3_spec := by
  intro n u eL eR hu
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hL,hR⟩ := hu i
  linarith only [hL,hR]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
