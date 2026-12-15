import BerlekampWelchRsDag.Specs
import Mathlib.Algebra.Polynomial.Degree.Defs

open scoped Classical

namespace BerlekampWelchRsDag.DifferencePolynomialDegreeCapAdapter


theorem diff_poly_deg_bw_ok : BerlekampWelchRsDag.Specs.DifferencePolynomialDegreeCapAdapterSpec := by
  intro k e P E Q hk hp he hq
  right
  have hq' : Q.natDegree < k + e := by
    rcases hq with rfl | hq
    · simpa using (show 0 < k + e by omega)
    · exact hq
  have hpe : (P * E).natDegree < k + e :=
    Polynomial.natDegree_mul_le.trans_lt (by omega)
  exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨hq', hpe⟩)

end BerlekampWelchRsDag.DifferencePolynomialDegreeCapAdapter
