import ZetaOneLineDag.Specs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace ZetaOneLineDag.CompactBand10To1000ZetaOneLineWitness

theorem compact_band_zeta_1line_ok : Specs.CompactBand10To1000ZetaOneLineWitnessSpec := by
  let f : ℝ → ℂ := fun t => 1 + (t : ℂ) * Complex.I
  have hf : Continuous f := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta (f t)‖) (Set.Icc 10 1000) := by
    intro t ht
    have hone : f t ≠ 1 := by
      intro h
      have him : (f t).im = (1 : ℂ).im := congrArg Complex.im h
      have ht0 : t = 0 := by simpa [f, Complex.mul_im] using him
      exact (not_le_of_gt (show (0 : ℝ) < 10 by norm_num)) (ht0 ▸ ht.1)
    exact ((differentiableAt_riemannZeta hone).continuousAt.comp hf.continuousAt).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max B 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro t h10 h1000
  exact (hB ⟨t, ⟨h10,h1000⟩, rfl⟩).trans (le_max_left _ _)

#print axioms compact_band_zeta_1line_ok

end ZetaOneLineDag.CompactBand10To1000ZetaOneLineWitness
