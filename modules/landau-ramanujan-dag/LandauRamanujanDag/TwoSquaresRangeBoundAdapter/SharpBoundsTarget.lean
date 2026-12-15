import LandauRamanujanDag.Specs

open scoped Classical

namespace LandauRamanujanDag.TwoSquaresRangeBoundAdapter

theorem two_squares_range_bound_ok : LandauRamanujanDag.Specs.TwoSquaresRangeBoundAdapterSpec := by
  intro N n _ hn
  constructor
  · rintro ⟨a, b, hab⟩
    have hsq (t : ℕ) : t ≤ t ^ 2 := by
      cases t with
      | zero => decide
      | succ t =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, by have := hsq a; omega⟩,
      b, Finset.mem_Icc.mpr ⟨Nat.zero_le b, by have := hsq b; omega⟩, hab⟩
  · rintro ⟨a, _, b, _, hab⟩
    exact ⟨a, b, hab⟩

end LandauRamanujanDag.TwoSquaresRangeBoundAdapter
