import W12SkewedChi2U11Dag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12SkewedChi2U11Dag.PointwiseSedrakyanReciprocalBoundWitness


theorem sedrakyan_recip_ok : W12SkewedChi2U11Dag.Specs.PointwiseSedrakyanReciprocalBoundWitnessSpec := by
  intro p q hp hq
  have hpq := add_pos hp hq
  have he : (121 : ℝ) / q + 1 / p - (144 : ℝ) / (p + q) =
      ((11 : ℝ) * p - q)^2 / (p * q * (p + q)) := by
    field_simp [hp.ne', hq.ne', hpq.ne']
    <;> ring1
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hp.le hq.le) hpq.le)

end W12SkewedChi2U11Dag.PointwiseSedrakyanReciprocalBoundWitness
