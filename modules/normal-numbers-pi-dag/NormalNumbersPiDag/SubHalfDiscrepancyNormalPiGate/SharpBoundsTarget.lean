import NormalNumbersPiDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace NormalNumbersPiDag.SubHalfDiscrepancyNormalPiGate


theorem sub_half_normal_pi_gate_ok : NormalNumbersPiDag.Specs.SubHalfDiscrepancyNormalPiGateSpec := by
  intro habove hinterior hhalf hbelow ε hε
  rcases lt_trichotomy ε (1 / 2 : ℝ) with hlt | heq | hgt
  · obtain ⟨N₀, _, hN₀⟩ := hbelow ε hε hlt
    exact ⟨N₀, hN₀⟩
  · subst ε
    exact ⟨4, fun N hN => hhalf hinterior N hN⟩
  · exact ⟨1, fun N hN => habove ε hgt N hN⟩

end NormalNumbersPiDag.SubHalfDiscrepancyNormalPiGate
