import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-spiked-covariance-rayleigh-n3-a1-b3` — Matrix Analysis & RMT · Spiked Covariance Rayleigh Bounds):
    Spiked Covariance Top Rayleigh Eigenvalue of 1I_3 + 3·11ᵀ (Dimension n = 3).
    Exact top eigenvalue λ_max = 1 + 3·3 = 10 of the equicorrelated spiked matrix 1I_3 + 311ᵀ, improving the nuclear-trace bound Tr = 12. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : Fin 3 → ℝ,
    (1 : ℝ) * (∑ i : Fin 3, (x i) ^ 2) + (3 : ℝ) * (∑ i : Fin 3, x i) ^ 2 ≤
      C * (∑ i : Fin 3, (x i) ^ 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (10 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro x
  have h : (∑ i : Fin 3, x i)^2 ≤ (3 : ℝ) * (∑ i : Fin 3, (x i)^2) := by
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ => (1 : ℝ)))
  linarith only [h]

theorem least_bound (C : ℝ) (h : target_pred C) : (10 : ℝ) ≤ C := by
  have h' := h.2 (fun _ => 1)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h'
  norm_num at h'
  linarith only [h']

end SharpBounds

#print axioms SharpBounds.target_bound

#print axioms SharpBounds.least_bound
