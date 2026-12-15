import RiemannSiegelDag.Specs

open scoped Classical

namespace RiemannSiegelDag.ReverseTriangleHardyModulusAdapter

theorem reverse_triangle_hardy_z_ok : RiemannSiegelDag.Specs.ReverseTriangleHardyModulusAdapterSpec := by
  intro z u S E hu he
  have h := abs_norm_sub_norm_le z (u * (S : ℂ))
  rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans he

end RiemannSiegelDag.ReverseTriangleHardyModulusAdapter
