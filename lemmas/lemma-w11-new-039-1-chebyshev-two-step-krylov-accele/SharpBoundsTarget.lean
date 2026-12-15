import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-039-1-chebyshev-two-step-krylov-accele`) feeding `summit-w11-chebyshev-two-step-krylov-acceleration-cond-10` (Two-Step Chebyshev–Krylov Residual Contraction Theorem on Spectrum [1, 10]):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (39, 12)) -/
def w11_new_039_1_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (39 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (12 : ℝ) * eR i) →
    (51 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (468 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_039_1_spec := by
  intro n u eL eR hu
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hL,hR⟩ := hu i
  linarith only [hL,hR]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
