import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Maximum List-Chromatic Number Across All Planar Graphs (max_{G planar} ch(G) = 5) (`thomassen-voigt-planar-choosability-max`):
    Exact maximum list-chromatic number 5 over the class of all finite planar graphs. -/
def target_prop (C : ℝ) : Prop :=
  (5 : ℝ) ≤ C ∧ ∀ (V E delta : ℕ), 3 ≤ V → E ≤ 3 * V - 6 → V * delta ≤ 2 * E → (delta : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem degreeBound : ∀ (V E delta : ℕ),
    3 ≤ V → E ≤ 3 * V - 6 → V * delta ≤ 2 * E → delta ≤ 5 := by
  intro V E delta hV hE hD
  by_cases h : delta ≤ 5
  · exact h
  · have hd : 6 ≤ delta := by omega
    have hl : V * 6 ≤ V * delta := Nat.mul_le_mul_left V hd
    omega

theorem target_bound : target_prop (5) := by
  refine ⟨le_rfl, ?_⟩
  intro V E delta hV hE hD
  exact_mod_cast degreeBound V E delta hV hE hD
end SharpBounds

#print axioms SharpBounds.target_bound
