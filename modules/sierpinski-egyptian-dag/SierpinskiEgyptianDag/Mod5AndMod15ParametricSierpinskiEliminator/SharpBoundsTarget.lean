import SierpinskiEgyptianDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace SierpinskiEgyptianDag.Mod5AndMod15ParametricSierpinskiEliminator


theorem mod5_15_sierpinski_ok : SierpinskiEgyptianDag.Specs.Mod5AndMod15ParametricSierpinskiEliminatorSpec := by
  intro n hn hm
  rcases hm with h3 | h4 | h15
  · let k := n / 5
    have he : n = 5 * k + 3 := by dsimp [k]; omega
    have hp : 1 ≤ (k + 1) * n := Nat.mul_pos (by omega) (by omega)
    refine ⟨k + 1, (k + 1) * n, (k + 1) * n, by omega, hp, hp, ?_⟩
    rw [he]
    ring
  · let k := n / 5
    have he : n = 5 * k + 4 := by dsimp [k]; omega
    have hp : 1 ≤ 2 * (k + 1) * n := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    refine ⟨k + 1, 2 * (k + 1) * n, 2 * (k + 1) * n, by omega, hp, hp, ?_⟩
    rw [he]
    ring
  · let k := n / 15
    have he : n = 15 * k + 2 := by dsimp [k]; omega
    refine ⟨3 * k + 1, (3 * k + 1) * (6 * k + 1), n * (6 * k + 1), by omega,
      Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega), ?_⟩
    rw [he]
    ring

end SierpinskiEgyptianDag.Mod5AndMod15ParametricSierpinskiEliminator
