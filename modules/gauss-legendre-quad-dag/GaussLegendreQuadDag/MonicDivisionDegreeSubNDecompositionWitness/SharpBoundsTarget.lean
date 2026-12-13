import GaussLegendreQuadDag.Specs
import Mathlib.Algebra.Polynomial.Div

open scoped Classical

namespace GaussLegendreQuadDag.MonicDivisionDegreeSubNDecompositionWitness


theorem monic_div_deg_sub_n_ok : GaussLegendreQuadDag.Specs.MonicDivisionDegreeSubNDecompositionWitnessSpec := by
  intro n P f hn hm hd hf
  have hP1 : P ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hd
    omega
  refine ⟨f /ₘ P, f %ₘ P, ?_, ?_, ?_⟩
  · simpa only [add_comm, mul_comm] using (Polynomial.modByMonic_add_div f P).symm
  · rw [Polynomial.natDegree_divByMonic f hm, hd]
    omega
  · rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt f hm hP1

end GaussLegendreQuadDag.MonicDivisionDegreeSubNDecompositionWitness
