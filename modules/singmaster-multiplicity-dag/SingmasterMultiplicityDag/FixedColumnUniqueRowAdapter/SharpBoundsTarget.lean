import SingmasterMultiplicityDag.Specs
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SingmasterMultiplicityDag.FixedColumnUniqueRowAdapter


theorem fixed_column_unique_row_ok : SingmasterMultiplicityDag.Specs.FixedColumnUniqueRowAdapterSpec := by

  intro k n₁ n₂ hk hk₁ hlt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : Nat.choose n₁ j.succ < Nat.choose n₁.succ j.succ := by
    rw [Nat.choose_succ_succ]
    have hp := Nat.choose_pos (by omega : j ≤ n₁)
    omega
  exact h1.trans_le (Nat.choose_le_choose _ (by omega))


end SingmasterMultiplicityDag.FixedColumnUniqueRowAdapter
