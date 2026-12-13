import PollockTetrahedralDag.Specs

open scoped Classical

namespace PollockTetrahedralDag.SixMulTetrahedralExactIdentityAdapter


theorem six_mul_tet_eq_ok : PollockTetrahedralDag.Specs.SixMulTetrahedralExactIdentityAdapterSpec := by
  intro k
  have hmod : k * (k + 1) * (k + 2) % 6 = 0 := by
    rw [Nat.mul_mod (k * (k + 1)) (k + 2), Nat.mul_mod k (k + 1),
      Nat.add_mod k 1, Nat.add_mod k 2]
    have h : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;> rw [h]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)

end PollockTetrahedralDag.SixMulTetrahedralExactIdentityAdapter
