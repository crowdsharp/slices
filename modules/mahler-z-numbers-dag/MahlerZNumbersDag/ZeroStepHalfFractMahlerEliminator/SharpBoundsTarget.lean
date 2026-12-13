import MahlerZNumbersDag.Specs

namespace MahlerZNumbersDag.ZeroStepHalfFractMahlerEliminator

open Specs

theorem zero_step_half_fract_ok : ZeroStepHalfFractMahlerEliminatorSpec := by
  intro x hx
  exact ⟨0, by simpa using hx⟩

#print axioms zero_step_half_fract_ok

end MahlerZNumbersDag.ZeroStepHalfFractMahlerEliminator
