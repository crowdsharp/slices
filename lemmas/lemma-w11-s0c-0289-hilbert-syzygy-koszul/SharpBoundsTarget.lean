import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0289-hilbert-syzygy-koszul`) feeding `summit-hilbert-syzygy-koszul` (Hilbert Polynomials, Syzygy Theorem & Koszul Resolutions Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (32, 8)) -/
def w11_s0c_0289_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (32 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (40 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (256 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0289_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith only [(h i).1,(h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
