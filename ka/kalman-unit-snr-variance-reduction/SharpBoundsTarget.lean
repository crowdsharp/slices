import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kalman Unit-SNR Posterior Variance Contraction Factor (P⁺ ≤ C · P when h² P ≥ R) (`kalman-unit-snr-variance-reduction`):
    Exact sharp posterior variance contraction factor C = 1/2 for a Kalman measurement update at SNR >= 1. -/
def KalmanUnitSnrVarianceReductionBound (C : ℝ) : Prop :=
  ∀ (P R h : ℝ),
    0 < P → 0 < R → R ≤ (h ^ 2) * P →
    ∃ K : ℝ, ((1 - K * h) ^ 2) * P + (K ^ 2) * R ≤ C * P

end SharpBounds

namespace SharpBounds
private theorem joseph {P R h : ℝ} (K : ℝ) (he : 0<h^2*P+R) :
    (1-K*h)^2*P+K^2*R=(h^2*P+R)*(K-P*h/(h^2*P+R))^2+P*R/(h^2*P+R) := by
  field_simp [he.ne']
  <;> ring

theorem target_bound : KalmanUnitSnrVarianceReductionBound (1/2) := by
  intro P R h hp hr hs
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg h) hp.le) hr
  refine ⟨P*h/(h^2*P+R),?_⟩
  rw [joseph _ hd,sub_self,zero_pow (by decide),mul_zero,zero_add]
  apply (div_le_iff₀ hd).2
  nlinarith only [mul_le_mul_of_nonneg_left hs hp.le]
end SharpBounds

#print axioms SharpBounds.target_bound
