import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bandit Pseudo-Regret Gap Decomposition & Worst-Case Cauchy–Schwarz Conversion (`lemma-bandit-regret-gap-decomposition`): Converts per-arm quadratic energy bounds N_i Δ_i² ≤ M into worst-case gap-free √(K T M) bandit pseudo-regret via Cauchy–Schwarz. -/
def lemma_bandit_regret_gap_decomposition_spec : Prop :=
  ∀ (K : ℕ) (N mu : Fin K → ℝ) (mu_star T M : ℝ),
    1 ≤ K → 0 ≤ M →
    (∀ i : Fin K, 0 ≤ N i ∧ mu i ≤ mu_star) →
    (∑ i : Fin K, N i = T) →
    (∀ i : Fin K, N i * (mu_star - mu i) ^ 2 ≤ M) →
    T * mu_star - (∑ i : Fin K, N i * mu i) = (∑ i : Fin K, N i * (mu_star - mu i)) ∧
    (∑ i : Fin K, N i * (mu_star - mu i)) ^ 2 ≤ (K : ℝ) * T * M

private theorem regret {K : ℕ} (N D : Fin K → ℝ) (T M : ℝ) (hM : 0≤M)
    (hN : ∀ i, 0≤N i) (ht : ∑ i, N i=T) (h : ∀ i, N i*(D i)^2≤M) :
    (∑ i, N i*D i)^2≤K*T*M := by
  have he (i : Fin K) : (N i*D i)^2 ≤ N i*M := calc
    _ = N i*(N i*(D i)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h i) (hN i)
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hN i)
    (fun (_ : Fin K) _ => hM) (fun i _ => he i)
  simpa [ht,nsmul_eq_mul,mul_left_comm,mul_assoc] using hh

theorem target_lemma : lemma_bandit_regret_gap_decomposition_spec := by
  intro K N mu b T M _ hM hN ht hm
  constructor
  · simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ht]
  · exact regret N (fun i => b-mu i) T M hM (fun i => (hN i).1) ht hm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
