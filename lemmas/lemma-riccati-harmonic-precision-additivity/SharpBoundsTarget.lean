import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kalman Information-Filter Precision Additivity ((P⁺)⁻¹ = P⁻¹ + h² R⁻¹) (`lemma-riccati-harmonic-precision-additivity`): In information form, a linear measurement adds Fisher information h² / R directly to prior precision 1 / P. -/
def lemma_riccati_harmonic_precision_additivity_spec : Prop :=
  ∀ (P R h : ℝ),
    0 < P → 0 < R →
    1 / ((P * R) / ((h ^ 2) * P + R)) = (1 / P) + ((h ^ 2) / R)

theorem target_lemma : lemma_riccati_harmonic_precision_additivity_spec := by
  intro P R h hp hr
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg h) hp.le) hr
  field_simp [hp.ne',hr.ne',hd.ne']
  <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
