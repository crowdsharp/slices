import HappyEndingDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace HappyEndingDag.TriangleMThreeHappyEndingWitness


theorem triangle_m3_happy_ending_ok : HappyEndingDag.Specs.TriangleMThreeHappyEndingWitnessSpec := by
  intro pts hpts
  have hn := hpts 0 1 2 (by decide) (by decide) (by decide)
  have opp : Specs.cross2D (pts 1) (pts 0) (pts 2) = -Specs.cross2D (pts 0) (pts 1) (pts 2) := by
    unfold Specs.cross2D
    ring
  have only_order (a b c : Fin 3) (hab : a < b) (hbc : b < c) :
      a = 0 ∧ b = 1 ∧ c = 2 := ⟨by omega, by omega, by omega⟩
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨Equiv.swap (0 : Fin 3) 1, (Equiv.swap _ _).injective, ?_⟩
    intro a b c hab hbc
    obtain ⟨rfl, rfl, rfl⟩ := only_order a b c hab hbc
    simpa [Equiv.swap_apply_def, opp] using neg_pos.mpr h
  · refine ⟨id, Function.injective_id, ?_⟩
    intro a b c hab hbc
    obtain ⟨rfl, rfl, rfl⟩ := only_order a b c hab hbc
    exact h

end HappyEndingDag.TriangleMThreeHappyEndingWitness
