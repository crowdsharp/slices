import SquarefreePolyDag.Specs
import Mathlib.Tactic.NormNum

namespace SquarefreePolyDag.LocalSquareObstructionNecessityWitness

theorem local_sq_obstr_poly_ok : Specs.LocalSquareObstructionNecessityWitnessSpec := by
  intro n
  refine ⟨⟨n^2+1, by norm_num⟩, ?_⟩
  intro h
  have hh := h 2 ⟨(n^2+1).natAbs, by rw [Int.natAbs_mul]; norm_num⟩
  simp at hh

#print axioms local_sq_obstr_poly_ok
end SquarefreePolyDag.LocalSquareObstructionNecessityWitness
