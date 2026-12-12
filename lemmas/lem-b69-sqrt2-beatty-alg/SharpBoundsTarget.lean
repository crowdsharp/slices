import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- √2 Beatty Identity: 1/√2 + 1/(2 + √2) = 1 -/
noncomputable def lem_b69_sqrt2_beatty_alg_spec : Prop :=
  ∃ (α β : ℝ), α = Real.sqrt 2 ∧ β = 2 + Real.sqrt 2 ∧ 1 / α + 1 / β = 1 ∧ Irrational α

theorem target_lemma : lem_b69_sqrt2_beatty_alg_spec := by
  refine ⟨Real.sqrt 2,2+Real.sqrt 2,rfl,rfl,?_,irrational_sqrt_two⟩

  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpos' : 0 < 2 + Real.sqrt 2 := by linarith
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hpos.ne',hpos'.ne']
  nlinarith only [hs]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
