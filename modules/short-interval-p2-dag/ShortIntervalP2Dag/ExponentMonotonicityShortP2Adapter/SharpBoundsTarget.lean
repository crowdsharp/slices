import ShortIntervalP2Dag.Specs

open scoped Classical

namespace ShortIntervalP2Dag.ExponentMonotonicityShortP2Adapter


theorem exp_mono_short_p2_ok : ShortIntervalP2Dag.Specs.ExponentMonotonicityShortP2AdapterSpec := by
  intro ε₁ ε₂ N _ he hN
  have hb : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow := Real.rpow_le_rpow_of_exponent_le hb he
  exact Finset.Icc_subset_Icc le_rfl (Nat.add_le_add_left (Nat.ceil_mono hpow) N)

end ShortIntervalP2Dag.ExponentMonotonicityShortP2Adapter
