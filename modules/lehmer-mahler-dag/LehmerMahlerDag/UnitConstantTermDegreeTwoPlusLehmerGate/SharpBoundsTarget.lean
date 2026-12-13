import LehmerMahlerDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LehmerMahlerDag.UnitConstantTermDegreeTwoPlusLehmerGate


theorem unit_const_deg2_lehmer_gate_ok : LehmerMahlerDag.Specs.UnitConstantTermDegreeTwoPlusLehmerGateSpec := by
  intro hlinear hlarge _ htail
  obtain ⟨c, hc, hc₁, htail⟩ := htail
  refine ⟨c, hc, ?_⟩
  intro P hP hirr h0 hr
  have htwo : 1 + c ≤ 2 := by linarith
  by_cases hdeg : P.natDegree = 1
  · exact htwo.trans (hlinear P hP hdeg h0 hr)
  by_cases ha : 2 ≤ (P.coeff 0).natAbs
  · exact htwo.trans (hlarge P hP ha)
  have hpos : P.natDegree ≠ 0 := fun h => hirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hP h ▸ isUnit_one)
  have hunit : (P.coeff 0).natAbs = 1 := by
    have hneq : (P.coeff 0).natAbs ≠ 0 := fun h => h0 (Int.natAbs_eq_zero.mp h)
    omega
  exact htail P hP hirr (by omega) hunit hr

end LehmerMahlerDag.UnitConstantTermDegreeTwoPlusLehmerGate
