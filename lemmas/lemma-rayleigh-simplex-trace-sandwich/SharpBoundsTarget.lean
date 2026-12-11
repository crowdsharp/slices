import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rayleigh Basis-Vector Trace Sandwich (n · λ_min ≤ tr(A) ≤ n · λ_max) (`lemma-rayleigh-simplex-trace-sandwich`): Evaluates a quadratic form on standard basis vectors e_k to sandwich the matrix trace between n · λ_min and n · λ_max. -/
def lemma_rayleigh_simplex_trace_sandwich_spec : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (lam_min lam_max : ℝ),
    1 ≤ n →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      lam_min ≤ (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ∧
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ≤ lam_max) →
    (n : ℝ) * lam_min ≤ (∑ i : Fin n, A i i) ∧
    (∑ i : Fin n, A i i) ≤ (n : ℝ) * lam_max

theorem target_lemma : lemma_rayleigh_simplex_trace_sandwich_spec := by
  intro n A lo hi hn h
  have hd (i : Fin n) : lo≤A i i ∧ A i i≤hi := by
    let e (j : Fin n) : ℝ := if j=i then 1 else 0
    have hn : ∑ j,(e j)^2=1 := by simp [e,ite_pow]
    simpa [e,ite_mul,mul_ite] using h e hn
  constructor
  · simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hd i).1)
  · simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hd i).2)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
