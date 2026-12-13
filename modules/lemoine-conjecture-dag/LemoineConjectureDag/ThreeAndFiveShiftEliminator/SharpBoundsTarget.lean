import LemoineConjectureDag.Specs

namespace LemoineConjectureDag.ThreeAndFiveShiftEliminator

open Specs

theorem three_five_shift_lemoine_ok : ThreeAndFiveShiftEliminatorSpec := by
  intro n hn ho h
  rcases h with h3 | h5
  · exact ⟨3, (n - 3) / 2, Nat.prime_three, h3, by omega⟩
  · exact ⟨5, (n - 5) / 2, by decide, h5, by omega⟩

#print axioms three_five_shift_lemoine_ok

end LemoineConjectureDag.ThreeAndFiveShiftEliminator
