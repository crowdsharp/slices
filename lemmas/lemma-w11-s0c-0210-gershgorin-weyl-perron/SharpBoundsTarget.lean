import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0210-gershgorin-weyl-perron`) feeding `summit-gershgorin-weyl-perron` (Gershgorin, Weyl, Hoffman–Wielandt & Perron–Frobenius):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (39, 6)) -/
def w11_s0c_0210_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (39 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (6 : ℝ) * eR i) →
    (45 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (234 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0210_spec := by
  intro n u l r h
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := h i
  linarith only [hi.1,hi.2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
