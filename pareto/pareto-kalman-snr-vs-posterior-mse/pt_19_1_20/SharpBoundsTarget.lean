import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Kalman Measurement SNR h² P / R vs. Normalized Posterior Variance P⁺ / P (`pareto-kalman-snr-vs-posterior-mse`):
    2D Kalman observation signal-to-noise ratio x vs. normalized posterior error variance y = 1/(1+x). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
  ∀ (P R h : ℝ),
    0 < P → 0 < R → (h ^ 2) * P = x * R →
    ∃ K : ℝ, ((1 - K * h) ^ 2) * P + (K ^ 2) * R ≤ y * P

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem joseph {P R h : ℝ} (K : ℝ) (he : 0<h^2*P+R) :
    (1-K*h)^2*P+K^2*R=(h^2*P+R)*(K-P*h/(h^2*P+R))^2+P*R/(h^2*P+R) := by
  field_simp [he.ne']
  <;> ring

theorem target_point : pareto_pred (19) (1/20) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro P R h hp hr hs
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg h) hp.le) hr
  refine ⟨P*h/(h^2*P+R),?_⟩
  rw [joseph _ hd,sub_self,zero_pow (by decide),mul_zero,zero_add]
  apply (div_le_iff₀ hd).2
  rw [hs]
  exact le_of_eq (by ring)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
