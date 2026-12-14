import ErdosUlamRationalDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace ErdosUlamRationalDag.OrthogonalRationalFrameForcesRationalCoordsEliminator


theorem orth_frame_rat_coords_ok : ErdosUlamRationalDag.Specs.OrthogonalRationalFrameForcesRationalCoordsEliminatorSpec := by

  intro d h S hd hh ho hx hy hdist q hq
  obtain ⟨r₀, e₀⟩ := hdist q hq _ ho
  obtain ⟨r₁, e₁⟩ := hdist q hq _ hx
  obtain ⟨r₂, e₂⟩ := hdist q hq _ hy
  norm_num at e₀ e₁ e₂
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  refine ⟨(r₀^2-r₁^2+d^2)/(2*d), (r₀^2-r₂^2+h^2)/(2*h), ?_, ?_⟩
  · push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) hd')).mpr
    nlinarith only [e₀, e₁]
  · push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) hh')).mpr
    nlinarith only [e₀, e₂]


end ErdosUlamRationalDag.OrthogonalRationalFrameForcesRationalCoordsEliminator
