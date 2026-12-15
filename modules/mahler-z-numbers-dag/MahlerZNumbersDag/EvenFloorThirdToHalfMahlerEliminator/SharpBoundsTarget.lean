import MahlerZNumbersDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MahlerZNumbersDag.EvenFloorThirdToHalfMahlerEliminator

open Specs

theorem even_floor_third_half_ok : EvenFloorThirdToHalfMahlerEliminatorSpec := by
  intro m f hlow hhigh
  refine ⟨1, ?_⟩
  have he : ((2 * (m : ℝ) + f) * (3 / 2 : ℝ) ^ (1 : ℕ)) =
      ↑(3 * m : ℕ) + (3 / 2 : ℝ) * f := by
    push_cast
    ring
  rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  linarith

#print axioms even_floor_third_half_ok

end MahlerZNumbersDag.EvenFloorThirdToHalfMahlerEliminator
