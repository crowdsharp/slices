import ZetaFiveIrrationalDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace ZetaFiveIrrationalDag.DirichletLinearFormIrrationalityAdapter

theorem dirichlet_irrat_crit_ok : Specs.DirichletLinearFormIrrationalityAdapterSpec := by
  intro α h
  rw [irrational_iff_ne_rational]
  intro a b hb hα
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hB : 0 < |(b : ℝ)| := abs_pos.mpr hbR
  obtain ⟨p, q, _, hpos, hsmall⟩ := h (1 / |(b : ℝ)|) (div_pos zero_lt_one hB)
  let z : ℤ := (q : ℤ) * a - p * b
  have hz : (z : ℝ) = (b : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by
    push_cast [z]
    rw [hα]
    field_simp [hbR]
  have hzPos : 0 < |(z : ℝ)| := by
    rw [hz, abs_mul]
    exact mul_pos hB hpos
  have hzInt : (0 : ℤ) < |z| := by exact_mod_cast hzPos
  have hzOne : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
  have hzSmall : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul]
    calc
      _ < |(b : ℝ)| * (1 / |(b : ℝ)|) := mul_lt_mul_of_pos_left hsmall hB
      _ = 1 := by field_simp [hB.ne']
  exact (not_lt_of_ge hzOne) hzSmall

#print axioms dirichlet_irrat_crit_ok
end ZetaFiveIrrationalDag.DirichletLinearFormIrrationalityAdapter
