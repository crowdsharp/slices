import LindelofSubconvexityDag.Specs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LindelofSubconvexityDag.CompactHeightBandZetaHalfBoundedEliminator

private noncomputable def line (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I

private theorem line_ne_one (t : ℝ) : line t ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [line, Complex.add_re, Complex.mul_re, Complex.div_re] at hh

private theorem line_continuous : Continuous line :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem compact_band_zeta_half_ok : LindelofSubconvexityDag.Specs.CompactHeightBandZetaHalfBoundedEliminatorSpec := by
  intro T hT
  let f (t : ℝ) := ‖riemannZeta (line t)‖
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t =>
    ((differentiableAt_riemannZeta (line_ne_one t)).continuousAt.comp line_continuous.continuousAt).norm)
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image (f := f) (K := Set.Icc (-T) T) hf.continuousOn
  refine ⟨max 1 b, (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _),?_⟩
  intro t _ ht
  exact (hb ⟨t, (abs_le.mp ht), rfl⟩).trans (le_max_right _ _)

end LindelofSubconvexityDag.CompactHeightBandZetaHalfBoundedEliminator
