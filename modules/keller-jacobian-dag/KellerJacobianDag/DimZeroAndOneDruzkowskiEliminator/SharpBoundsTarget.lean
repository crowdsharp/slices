import KellerJacobianDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace KellerJacobianDag.DimZeroAndOneDruzkowskiEliminator
open Specs

theorem dim01_druzkowski_ok : DimZeroAndOneDruzkowskiEliminatorSpec := by
  intro n A hn hJ
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · intro x y _
    funext i
    exact Fin.elim0 i
  · let M : Matrix (Fin 1) (Fin 1) ℝ := fun i j =>
        (if i = j then 1 else 0) + 3 * (∑ k : Fin 1, A i k * 1) ^ 2 * A i j
    have hm : M.det = 1 := hJ (fun _ => 1)
    rw [Matrix.det_fin_one] at hm
    simp [M] at hm
    have hzero : A 0 0 ^ 2 * A 0 0 = 0 := by nlinarith only [hm]
    have hA : A 0 0 = 0 := (mul_eq_zero.mp hzero).elim (fun h => sq_eq_zero_iff.mp h) id
    intro x y he
    funext i
    fin_cases i
    simpa [druzkowskiMap, Fin.sum_univ_one, hA] using congrFun he (0 : Fin 1)

#print axioms dim01_druzkowski_ok
end KellerJacobianDag.DimZeroAndOneDruzkowskiEliminator
