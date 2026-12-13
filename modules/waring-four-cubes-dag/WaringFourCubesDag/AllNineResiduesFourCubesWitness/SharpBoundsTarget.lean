import WaringFourCubesDag.Specs
import Mathlib.Tactic.IntervalCases

namespace WaringFourCubesDag.AllNineResiduesFourCubesWitness

open Specs

theorem all_nine_residues_four_cubes_ok : AllNineResiduesFourCubesWitnessSpec := by
  intro r hr
  interval_cases r
  · exact ⟨0, 0, 0, 0, rfl⟩
  · exact ⟨1, 0, 0, 0, rfl⟩
  · exact ⟨1, 1, 0, 0, rfl⟩
  · exact ⟨1, 1, 1, 0, rfl⟩
  · exact ⟨1, 1, 1, 1, rfl⟩
  · exact ⟨2, 2, 2, 2, rfl⟩
  · exact ⟨2, 2, 2, 0, rfl⟩
  · exact ⟨2, 2, 0, 0, rfl⟩
  · exact ⟨2, 0, 0, 0, rfl⟩

#print axioms all_nine_residues_four_cubes_ok

end WaringFourCubesDag.AllNineResiduesFourCubesWitness
