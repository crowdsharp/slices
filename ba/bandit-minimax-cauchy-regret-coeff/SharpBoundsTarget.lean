import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bandit Instance-to-Minimax Squared Regret Conversion Factor ((∑ N_i Δ_i)² ≤ C · K · T · M) (`bandit-minimax-cauchy-regret-coeff`):
    Exact sharp constant C = 1 converting per-arm pull bounds into minimax √(K T M) bandit regret. -/
def BanditMinimaxCauchyRegretCoeffBound (C : ℝ) : Prop :=
  ∀ (K : ℕ) (N Delta : Fin K → ℝ) (T M : ℝ),
    1 ≤ K → 0 ≤ M →
    (∀ i : Fin K, 0 ≤ N i ∧ 0 ≤ Delta i) →
    (∑ i : Fin K, N i = T) →
    (∀ i : Fin K, N i * (Delta i) ^ 2 ≤ M) →
    (∑ i : Fin K, N i * Delta i) ^ 2 ≤ C * (K : ℝ) * T * M

end SharpBounds

namespace SharpBounds
private theorem regret {K : ℕ} (N D : Fin K → ℝ) (T M : ℝ) (hM : 0≤M)
    (hN : ∀ i, 0≤N i) (ht : ∑ i, N i=T) (h : ∀ i, N i*(D i)^2≤M) :
    (∑ i, N i*D i)^2≤K*T*M := by
  have he (i : Fin K) : (N i*D i)^2 ≤ N i*M := calc
    _ = N i*(N i*(D i)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h i) (hN i)
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hN i)
    (fun (_ : Fin K) _ => hM) (fun i _ => he i)
  simpa [ht,nsmul_eq_mul,mul_left_comm,mul_assoc] using hh

theorem target_bound : BanditMinimaxCauchyRegretCoeffBound (1) := by
  intro K N D T M _ hM hh ht hm
  rw [one_mul]
  exact regret N D T M hM (fun i => (hh i).1) ht hm
end SharpBounds

#print axioms SharpBounds.target_bound
