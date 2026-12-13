import PettyEquilateralNormsDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace PettyEquilateralNormsDag.DimOneTwoPointsPettyEliminator


theorem d1_petty_2pts_ok : PettyEquilateralNormsDag.Specs.DimOneTwoPointsPettyEliminatorSpec := by
  intro normF hnorm hscale
  let e : Fin 1 → ℝ := fun _ => 1
  have hp : 0 < normF e := lt_of_le_of_ne (hnorm e).1 (Ne.symm fun h => by
    have he := ((hnorm e).2.mp h) 0
    norm_num [e] at he)
  have hunit : |(normF e)⁻¹| * normF e = 1 := by
    rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  let pts (i : Fin 2) : Fin 1 → ℝ := fun _ => (i.val : ℝ) * (normF e)⁻¹
  refine ⟨pts, ?_⟩
  intro i j hne
  have heq : (fun k => pts i k - pts j k) =
      (fun k => (pts i 0 - pts j 0) * e k) := by
    funext k
    simp [pts, e]
  rw [heq, hscale]
  fin_cases i <;> fin_cases j <;> norm_num [pts, abs_neg] at * <;> exact hunit

end PettyEquilateralNormsDag.DimOneTwoPointsPettyEliminator
