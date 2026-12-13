import BirkhoffVonNeumannDag.Specs
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace BirkhoffVonNeumannDag.DimOneSingletonBirkhoffEliminator


theorem dim_one_bvn_ok : BirkhoffVonNeumannDag.Specs.DimOneSingletonBirkhoffEliminatorSpec := by
  intro M _ rows
  refine ⟨1, fun _ => 1, fun _ => Equiv.refl _, le_rfl, fun _ => zero_le_one, by simp, ?_⟩
  intro i j
  have hj : j = i := Subsingleton.elim _ _
  subst j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa using rows 0

end BirkhoffVonNeumannDag.DimOneSingletonBirkhoffEliminator
