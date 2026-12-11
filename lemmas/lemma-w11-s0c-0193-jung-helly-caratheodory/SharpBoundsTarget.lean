import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0193-jung-helly-caratheodory`) feeding `summit-jung-helly-caratheodory` (Jung Circumradius, John Ellipsoid, Carathéodory & Radon):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (22, 6)) -/
def w11_s0c_0193_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (22 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (6 : ℝ) * eR i) →
    (28 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (132 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0193_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1,(h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
