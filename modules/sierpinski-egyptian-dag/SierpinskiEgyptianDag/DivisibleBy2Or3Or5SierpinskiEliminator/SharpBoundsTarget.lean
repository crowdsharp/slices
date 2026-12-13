import SierpinskiEgyptianDag.Specs
import Mathlib.Tactic.Ring.Basic

namespace SierpinskiEgyptianDag.DivisibleBy2Or3Or5SierpinskiEliminator

theorem div235_sierpinski_ok : Specs.DivisibleBy2Or3Or5SierpinskiEliminatorSpec := by
  intro n hn h
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, k, 2 * k, by omega, by omega, by omega, ?_⟩
    ring1
  · refine ⟨k, 3 * k, 3 * k, by omega, by omega, by omega, ?_⟩
    ring1
  · refine ⟨3 * k, 3 * k, 3 * k, by omega, by omega, by omega, ?_⟩
    ring1

#print axioms div235_sierpinski_ok

end SierpinskiEgyptianDag.DivisibleBy2Or3Or5SierpinskiEliminator
