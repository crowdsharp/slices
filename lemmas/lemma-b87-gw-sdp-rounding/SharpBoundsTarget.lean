import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace CrowdSharp.Lemmas

/-- Goemans–Williamson Random Hyperplane SDP Rounding Identity on [-1, 1):
    at the equilateral triangle correlation x = -1/2, (arccos x / π) / ((1 - x) / 2) = 8 / 9,
    and on [-1, 1) the GW ratio stays strictly positive. -/
noncomputable def lemma_b87_gw_sdp_rounding_spec : Prop :=
  (Real.arccos (-(1 : ℝ) / 2) / Real.pi) / ((1 - (-(1 : ℝ) / 2)) / 2) = (8 : ℝ) / 9 ∧
  ∀ x ∈ Set.Ico (-1 : ℝ) 1, 0 < (Real.arccos x / Real.pi) / ((1 - x) / 2)

theorem target_lemma : lemma_b87_gw_sdp_rounding_spec := by
  have hθ₀ : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hθ₁ : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos : Real.cos (2*Real.pi/3) = -(1:ℝ)/2 := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring

  refine ⟨?_, ?_⟩
  · rw [← hcos, Real.arccos_cos hθ₀ hθ₁]
    rw [hcos]
    field_simp [Real.pi_ne_zero]
    <;> ring
  · intro x hx
    exact div_pos (div_pos (Real.arccos_pos.mpr hx.2) Real.pi_pos) (by linarith [hx.2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
