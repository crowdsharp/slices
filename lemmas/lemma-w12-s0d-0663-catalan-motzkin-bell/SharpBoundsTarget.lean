import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0663-catalan-motzkin-bell`) feeding `summit-catalan-motzkin-bell` (Catalan, Motzkin, Bell, Narayana & Schröder Enumeration):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 8/18) -/
def w12_s0d_0663_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((8 : ℝ) / (18 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((16 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0663_spec := by
  intro n x
  have h (u : Fin n) :
      (∑ j : Fin n, (x u-x j)^2) =
        (n:ℝ)*(x u)^2 - 2*x u*(∑ j : Fin n, x j) + ∑ j : Fin n, (x j)^2 := by
    calc
      _ = ∑ j : Fin n, ((x u)^2 - 2*x u*x j + (x j)^2) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hmul : (∑ u : Fin n, 2 * x u * (∑ j : Fin n, x j)) =
      (2 * (∑ u : Fin n, x u)) * (∑ j : Fin n, x j) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hmul]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
