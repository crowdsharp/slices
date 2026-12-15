import MdsMainCodingDag.Specs
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

open scoped Classical

namespace MdsMainCodingDag.DimensionTwoProjectiveLineMdsEliminator


theorem dim_two_proj_line_mds_ok : MdsMainCodingDag.Specs.DimensionTwoProjectiveLineMdsEliminatorSpec := by
  intro F _ _ n G hG
  classical
  let slope (j : Fin n) : Option F :=
    if G 0 j = 0 then none else some (G 1 j / G 0 j)
  have hinj : Function.Injective slope := by
    intro i j heq
    by_contra hij
    let col : Fin 2 → Fin n := Fin.cases i (fun _ => j)
    have hcol : Function.Injective col := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hij (show i = j from hab)).elim
      · exact (hij (show j = i from hab).symm).elim
      · rfl
    have hd := hG ⟨col, hcol⟩
    apply hd
    rw [Matrix.det_fin_two]
    change G 0 i * G 1 j - G 0 j * G 1 i = 0
    by_cases hi : G 0 i = 0 <;> by_cases hj : G 0 j = 0
    · simp [hi, hj]
    · simp [slope, hi, hj] at heq
    · simp [slope, hi, hj] at heq
    · have hratio : G 1 i / G 0 i = G 1 j / G 0 j := by
        simpa [slope, hi, hj] using heq
      have hcross := (div_eq_div_iff hi hj).mp hratio
      apply sub_eq_zero.mpr
      simpa only [mul_comm (G 0 i), mul_comm (G 0 j)] using hcross.symm
  simpa using Fintype.card_le_of_injective slope hinj

end MdsMainCodingDag.DimensionTwoProjectiveLineMdsEliminator
