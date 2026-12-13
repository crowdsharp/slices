import WaringFourCubesDag.Specs
import Mathlib.Tactic.Ring.Basic

namespace WaringFourCubesDag.OctadicScalingAndCubicFamilyAdapter

open Specs

theorem octadic_scaling_cubic_family_ok : OctadicScalingAndCubicFamilyAdapterSpec := by
  constructor
  · intro k N h
    obtain ⟨a, b, c, d, rfl⟩ := h
    refine ⟨2 ^ k * a, 2 ^ k * b, 2 ^ k * c, 2 ^ k * d, ?_⟩
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, Nat.mul_comm 3 k, pow_mul]
    ring1
  · intro m hm
    refine ⟨m + 1, m - 1, 0, 0, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1 + j - 1 = j by omega]
    ring1

#print axioms octadic_scaling_cubic_family_ok

end WaringFourCubesDag.OctadicScalingAndCubicFamilyAdapter
