import GaleRyserRealizationDag.Specs

open scoped Classical

namespace GaleRyserRealizationDag.ZeroColumnsGaleRyserEliminator


theorem zero_cols_gr_ok : GaleRyserRealizationDag.Specs.ZeroColumnsGaleRyserEliminatorSpec := by
  intro m r c hmass
  have hzero : (∑ i, r i) = 0 := by simpa using hmass
  have hr (i : Fin m) : r i = 0 := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
  refine ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, ?_, fun j => Fin.elim0 j⟩
  intro i
  simp [hr i]

end GaleRyserRealizationDag.ZeroColumnsGaleRyserEliminator
