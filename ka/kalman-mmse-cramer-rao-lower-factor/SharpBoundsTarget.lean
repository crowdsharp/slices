import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Linear MMSE Posterior Variance Floor (∀ K, (1 − K h)² P + K² R ≥ C · P R / (h² P + R)) (`kalman-mmse-cramer-rao-lower-factor`):
    Exact sharp optimality floor C = 1 on posterior MSE across all linear filter gains. -/
def KalmanMmseCramerRaoLowerFactorBound (C : ℝ) : Prop :=
  ∀ (P R h K : ℝ),
    0 < P → 0 < R →
    C * ((P * R) / ((h ^ 2) * P + R)) ≤ ((1 - K * h) ^ 2) * P + (K ^ 2) * R

end SharpBounds

namespace SharpBounds
private theorem joseph {P R h : ℝ} (K : ℝ) (he : 0<h^2*P+R) :
    (1-K*h)^2*P+K^2*R=(h^2*P+R)*(K-P*h/(h^2*P+R))^2+P*R/(h^2*P+R) := by
  field_simp [he.ne']
  <;> ring

theorem target_bound : KalmanMmseCramerRaoLowerFactorBound (1) := by
  intro P R h K hp hr
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg h) hp.le) hr
  rw [one_mul,joseph K hd]
  exact le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))
end SharpBounds

#print axioms SharpBounds.target_bound
