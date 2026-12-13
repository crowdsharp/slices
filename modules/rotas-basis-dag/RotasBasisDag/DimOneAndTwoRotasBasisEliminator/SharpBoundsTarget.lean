import RotasBasisDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

namespace RotasBasisDag.DimOneAndTwoRotasBasisEliminator

open Specs

private def cross (B : Fin 2 → Fin 2 → Fin 2 → ℝ) (a b : Fin 2) : ℝ :=
  B 0 a 0 * B 1 b 1 - B 0 a 1 * B 1 b 0

private theorem cross_identity (B : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    (Matrix.of (B 0)).det * (Matrix.of (B 1)).det =
      cross B 0 0 * cross B 1 1 - cross B 0 1 * cross B 1 0 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, cross]
  ring1

theorem dim12_rotas_basis_ok : DimOneAndTwoRotasBasisEliminatorSpec := by
  intro n B hn hle hdet
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · refine ⟨fun _ => Equiv.refl _, ?_⟩
    intro c
    have hc : c = 0 := Subsingleton.elim _ _
    subst c
    change (Matrix.of fun r j => B r 0 j).det ≠ 0
    have hb : (Matrix.of (B 0)).det ≠ 0 := hdet 0
    rw [Matrix.det_fin_one]
    simpa only [Matrix.det_fin_one, Matrix.of_apply] using hb
  · have hprod : (Matrix.of (B 0)).det * (Matrix.of (B 1)).det ≠ 0 :=
      mul_ne_zero (hdet 0) (hdet 1)
    rw [cross_identity] at hprod
    by_cases hdiag : cross B 0 0 * cross B 1 1 = 0
    · have hoff : cross B 0 1 * cross B 1 0 ≠ 0 := by
        intro hzero
        exact hprod (by simp only [hdiag, hzero, sub_zero])
      let σ : Fin 2 → Equiv.Perm (Fin 2) := Fin.cases (Equiv.refl _) (fun _ => Equiv.swap 0 1)
      refine ⟨σ, fun c => ?_⟩
      change (Matrix.of fun r j => B r (σ r c) j).det ≠ 0
      rw [Matrix.det_fin_two]
      change cross B c (Equiv.swap 0 1 c) ≠ 0
      fin_cases c
      · change cross B 0 1 ≠ 0
        exact left_ne_zero_of_mul hoff
      · change cross B 1 0 ≠ 0
        exact right_ne_zero_of_mul hoff
    · refine ⟨fun _ => Equiv.refl _, fun c => ?_⟩
      change (Matrix.of fun r j => B r c j).det ≠ 0
      rw [Matrix.det_fin_two]
      change cross B c c ≠ 0
      fin_cases c
      · exact left_ne_zero_of_mul hdiag
      · exact right_ne_zero_of_mul hdiag

#print axioms dim12_rotas_basis_ok

end RotasBasisDag.DimOneAndTwoRotasBasisEliminator
