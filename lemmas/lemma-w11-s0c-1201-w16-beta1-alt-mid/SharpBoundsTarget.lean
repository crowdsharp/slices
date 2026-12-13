import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1201-w16-beta1-alt-mid`) feeding `summit-w16-beta1-alt-mid` (Dirichlet Beta β(1) Partial Sums Mid-Scale Envelope Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (41, 29)) -/
def w11_s0c_1201_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (41 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (29 : ℝ) * eR i) →
    (70 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (1189 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_1201_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hL, hR⟩ := h i
  linarith only [hL,hR]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
