import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Collatz–Wielandt Sub-Invariance Lower Bound (A x ≥ α x, x > 0 ⇒ ρ ≥ α) (`lemma-collatz-wielandt-subeigenvalue`): If A ≥ 0 has positive left eigenvector u > 0 with eigenvalue ρ and positive vector x > 0 satisfies A x ≥ α x coordinatewise, then ρ ≥ α. -/
def lemma_collatz_wielandt_subeigenvalue_spec : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (u x : Fin n → ℝ) (ρ α : ℝ),
    1 ≤ n →
    (∀ i : Fin n, 0 < u i ∧ 0 < x i) →
    (∀ j : Fin n, (∑ i : Fin n, u i * A i j) = ρ * u j) →
    (∀ i : Fin n, α * x i ≤ ∑ j : Fin n, A i j * x j) →
    α ≤ ρ

theorem target_lemma : lemma_collatz_wielandt_subeigenvalue_spec := by
  intro n A u x ρ a hn hx he hr
  let i₀ : Fin n := ⟨0,by omega⟩
  have hp : 0<∑ i, u i*x i := Finset.sum_pos (fun i _ => mul_pos (hx i).1 (hx i).2) ⟨i₀,Finset.mem_univ _⟩
  apply le_of_mul_le_mul_right _ hp
  calc
    a*(∑ i,u i*x i) = ∑ i, u i*(a*x i) := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ac_rfl
    _ ≤ ∑ i,u i*(∑ j,A i j*x j) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hx i).1.le
    _ = ∑ j,(∑ i,u i*A i j)*x j := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = ρ*∑ i,u i*x i := by simp only [he,Finset.mul_sum,mul_assoc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
