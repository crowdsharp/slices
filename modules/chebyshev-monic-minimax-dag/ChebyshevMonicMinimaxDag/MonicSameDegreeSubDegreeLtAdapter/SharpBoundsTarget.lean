import ChebyshevMonicMinimaxDag.Specs
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

open scoped Classical

namespace ChebyshevMonicMinimaxDag.MonicSameDegreeSubDegreeLtAdapter


theorem monic_sub_deg_lt_ok : ChebyshevMonicMinimaxDag.Specs.MonicSameDegreeSubDegreeLtAdapterSpec := by
  intro n C P hn hC hP hm hn'
  have hc : Polynomial.IsMonicOfDegree C n := ⟨hm, hC⟩
  have hp : Polynomial.IsMonicOfDegree P n := ⟨hn', hP⟩
  exact Or.inr (Polynomial.IsMonicOfDegree.natDegree_sub_lt (by omega) hc hp)

end ChebyshevMonicMinimaxDag.MonicSameDegreeSubDegreeLtAdapter
