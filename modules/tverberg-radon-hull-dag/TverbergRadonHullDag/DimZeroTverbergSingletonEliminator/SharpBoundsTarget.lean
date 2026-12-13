import TverbergRadonHullDag.Specs
import Mathlib.Tactic.NormNum

namespace TverbergRadonHullDag.DimZeroTverbergSingletonEliminator

theorem dim_zero_tverberg_ok : Specs.DimZeroTverbergSingletonEliminatorSpec := by
  intro r pts hr
  let e : Fin ((r - 1) * 1 + 1) ≃ Fin r := finCongr (by omega)
  refine ⟨e, fun _ => 1, Fin.elim0, fun _ => by norm_num, ?_, fun _ j => Fin.elim0 j⟩
  intro q
  have h : Finset.univ.filter (fun i => e i = q) = {e.symm q} := by
    ext i
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  simp [h]

#print axioms dim_zero_tverberg_ok
end TverbergRadonHullDag.DimZeroTverbergSingletonEliminator
