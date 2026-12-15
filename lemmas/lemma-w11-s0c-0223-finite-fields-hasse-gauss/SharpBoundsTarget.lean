import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0223-finite-fields-hasse-gauss`) feeding `summit-finite-fields-hasse-gauss` (Fermat, Wilson, Chevalley–Warning, Hasse–Weil & Gauss Sums):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (9, 7)) -/
def w11_s0c_0223_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (9 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (16 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (63 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0223_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1,(h i).2]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
