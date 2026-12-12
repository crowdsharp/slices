import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0222-cauchy-enestrom-gauss-lucas`) feeding `summit-cauchy-enestrom-gauss-lucas` (Cauchy, Fujiwara, Eneström–Kakeya, Gauss–Lucas & Samuelson):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (8, 7)) -/
def w11_s0c_0222_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (8 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (15 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (56 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0222_spec := by
  intro n u l r h
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := h i
  linarith only [hi.1,hi.2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
