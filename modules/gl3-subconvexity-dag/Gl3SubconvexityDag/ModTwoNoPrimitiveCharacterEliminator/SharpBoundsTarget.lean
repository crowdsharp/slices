import Gl3SubconvexityDag.Specs
import Mathlib.Tactic.FinCases

open scoped Classical

namespace Gl3SubconvexityDag.ModTwoNoPrimitiveCharacterEliminator


theorem mod2_no_primitive_char_ok : Gl3SubconvexityDag.Specs.ModTwoNoPrimitiveCharacterEliminatorSpec := by
  intro χ h
  have hu (u : (ZMod 2)ˣ) : u = 1 := by
    apply Units.ext
    have hne : u.val ≠ (0 : ZMod 2) := Units.ne_zero u
    generalize hval : u.val = x at hne ⊢
    fin_cases x
    · exact (hne rfl).elim
    · rfl
  have he : χ = 1 := by
    ext u
    rw [hu u]
    simp
  rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
  exact (by decide : (1 : ℕ) ≠ 2) h

end Gl3SubconvexityDag.ModTwoNoPrimitiveCharacterEliminator
