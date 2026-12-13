import RotasBasisDag.Specs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Fin.Basic

open scoped Classical

namespace RotasBasisDag.IdenticalBasesCyclicLatinRotaEliminator


theorem identical_bases_rota_ok : RotasBasisDag.Specs.IdenticalBasesCyclicLatinRotaEliminatorSpec := by
  intro n B hn hB
  let : NeZero n := ⟨by omega⟩
  refine ⟨fun r => Equiv.addLeft r, ?_⟩
  intro c
  let M : Matrix (Fin n) (Fin n) ℝ := B
  let perm : Equiv.Perm (Fin n) := Equiv.addRight c
  change (M.submatrix perm id).det ≠ 0
  rw [Matrix.det_permute perm M]
  exact mul_ne_zero (by exact_mod_cast Units.ne_zero (Equiv.Perm.sign perm)) hB

end RotasBasisDag.IdenticalBasesCyclicLatinRotaEliminator
