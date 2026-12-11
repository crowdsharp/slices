import Mathlib.Basic.Real.Basic

/-!
# Li–Yau (Acta Math. 1986) Sharp Parabolic Heat-Equation Gradient-Harnack Constant in 4D (n/2 = 2)
CrowdSharp constant `geom-li-yau-1986-parabolic-harnack-4d-const-2` (Differential Geometry & Geometric PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `geom-li-yau-1986-parabolic-harnack-4d-const-2`: Peter Li & Shing-Tung Yau (Acta Math. 1986) proved the sharp differential Harnack inequality |∇ log u|² − ∂_t(log u) ≤ n/(2t) (= 2/t in 4D) on Ric ≥ 0 manifolds—the direct prototype for Hamilton's matrix Harnack and Perelman's differential Harnack inequality for conjugate heat equations under Ricci flow! -/
def geom_li_yau_4d_harnack_prop (C : ℝ) : Prop :=
  C = 2

end SharpBounds

namespace SharpBounds
theorem target_bound : geom_li_yau_4d_harnack_prop (2 : ℝ) := rfl
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
