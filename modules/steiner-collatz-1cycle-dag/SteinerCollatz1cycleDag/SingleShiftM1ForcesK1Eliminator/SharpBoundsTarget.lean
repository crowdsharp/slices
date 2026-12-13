import SteinerCollatz1cycleDag.Specs

open scoped Classical

namespace SteinerCollatz1cycleDag.SingleShiftM1ForcesK1Eliminator


theorem single_shift_m1_k1_ok : SteinerCollatz1cycleDag.Specs.SingleShiftM1ForcesK1EliminatorSpec := by
  intro k hk hbig
  by_contra h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
  have hpow : (2 : ℕ)^a ≤ 3^a := Nat.pow_le_pow_left (by decide) a
  have hle : (2 : ℕ)^((2 + a) + 1) ≤ 3^(2 + a) := by
    rw [show 2 + a + 1 = 3 + a by omega, pow_add, pow_add]
    exact Nat.mul_le_mul (by decide) hpow
  exact (not_lt_of_ge hle) hbig

end SteinerCollatz1cycleDag.SingleShiftM1ForcesK1Eliminator
