import CarmichaelNumbersDag.Specs

open scoped Classical

namespace CarmichaelNumbersDag.ClampedExponentCarmichaelGate


theorem clamped_exponent_carmichael_gate_ok : CarmichaelNumbersDag.Specs.ClampedExponentCarmichaelGateSpec := by
  intro _ _ _ htail ε hε
  let η : ℝ := min ε (1/2)
  have hp : 0 < η := lt_min hε (by positivity)
  obtain ⟨N₀,hFour,hN₀⟩ := htail η hp (min_le_right _ _)
  refine ⟨N₀, fun N hN => ?_⟩
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : 1 - ε ≤ 1 - η := sub_le_sub_left (min_le_left _ _) _
  exact (Real.rpow_le_rpow_of_exponent_le hbase hr).trans (hN₀ N hN)

end CarmichaelNumbersDag.ClampedExponentCarmichaelGate
