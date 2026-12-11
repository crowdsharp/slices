import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kalman Joseph-Form MSE Exact Square-Completion Identity (`lemma-kalman-joseph-square-completion`): Proves the Joseph stabilized covariance formula equals the exact minimum variance P R / (h² P + R) plus non-negative quadratic gain error. -/
def lemma_kalman_joseph_square_completion_spec : Prop :=
  ∀ (P R h K : ℝ),
    0 < (h ^ 2) * P + R →
    ((1 - K * h) ^ 2) * P + (K ^ 2) * R =
      ((h ^ 2) * P + R) * ((K - (P * h) / ((h ^ 2) * P + R)) ^ 2) + (P * R) / ((h ^ 2) * P + R)

private theorem joseph {P R h : ℝ} (K : ℝ) (he : 0<h^2*P+R) :
    (1-K*h)^2*P+K^2*R=(h^2*P+R)*(K-P*h/(h^2*P+R))^2+P*R/(h^2*P+R) := by
  field_simp [he.ne']
  <;> ring

theorem target_lemma : lemma_kalman_joseph_square_completion_spec := by
  intro P R h K he
  exact joseph K he

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
