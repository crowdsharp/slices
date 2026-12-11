import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0310-black-scholes-crr-parity`) feeding `summit-black-scholes-crr-parity` (Black–Scholes, Put–Call Parity, CRR & Merton Option Pricing Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (10, 9)) -/
def w11_s0c_0310_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (10 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (19 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (90 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0310_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl, hr⟩ := h i
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
