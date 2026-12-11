import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kantorovich–Rubinstein 1-Lipschitz Weak Transport Duality (`lemma-wasserstein-weak-duality`): Standalone weak-duality lemma showing every 1-Lipschitz test function lower-bounds every transport coupling cost. -/
def lemma_wasserstein_weak_duality_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → Fin n → ℝ) (P Q f : Fin n → ℝ) (π : Fin n → Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ π i j ∧ |f i - f j| ≤ d i j) →
    (∀ i : Fin n, ∑ j : Fin n, π i j = P i) →
    (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) →
    (∑ i : Fin n, f i * (P i - Q i)) ≤ ∑ i : Fin n, ∑ j : Fin n, π i j * d i j

theorem target_lemma : lemma_wasserstein_weak_duality_spec := by
  intro n d P Q f π h hP hQ
  calc
    _ = (∑ i, ∑ j, f i*π i j) - ∑ j, ∑ i, f j*π i j := by
      simp only [mul_sub, Finset.sum_sub_distrib,←Finset.mul_sum,hP,hQ]
    _ = ∑ i, ∑ j, π i j*(f i-f j) := by
      rw [Finset.sum_comm (f:=fun j i => f j*π i j)]
      simp only [mul_sub,Finset.sum_sub_distrib,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h i j).2) (h i j).1

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
