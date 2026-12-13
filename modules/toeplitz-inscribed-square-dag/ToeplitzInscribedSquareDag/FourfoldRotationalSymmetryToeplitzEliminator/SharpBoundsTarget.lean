import ToeplitzInscribedSquareDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

namespace ToeplitzInscribedSquareDag.FourfoldRotationalSymmetryToeplitzEliminator

open Specs

theorem fourfold_rot_toeplitz_ok : FourfoldRotationalSymmetryToeplitzEliminatorSpec := by
  intro γ _ hinj hrot
  have h₁ := hrot 0
  rw [zero_add] at h₁
  have h₂ := hrot (1 / 4)
  rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at h₂
  have h₃ := hrot (1 / 2)
  rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at h₃
  have hne : γ 0 ≠ γ (1 / 4) := by
    intro h
    have he := hinj 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    norm_num at he
  refine ⟨0, 1 / 4, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hne, ?_⟩
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

#print axioms fourfold_rot_toeplitz_ok

end ToeplitzInscribedSquareDag.FourfoldRotationalSymmetryToeplitzEliminator
