import AgohGiugaPrimalityDag.Specs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace AgohGiugaPrimalityDag.EvenCompositesGiugaRejectionEliminator


theorem even_composite_giuga_reject_ok : AgohGiugaPrimalityDag.Specs.EvenCompositesGiugaRejectionEliminatorSpec := by
  intro n hn hEven hEq
  obtain ⟨m, rfl⟩ := hEven
  have hm : 2 ≤ m := by omega
  have hpos : 0 < 2 * m - 1 := by omega
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  let S := Finset.Icc 1 (2 * m - 1)
  let f := fun k : ℕ => (k : ZMod m) ^ (2 * m - 1)
  have hs (k : ℕ) (hk : k ∈ S) : 1 ≤ k ∧ k ≤ 2 * m - 1 := Finset.mem_Icc.mp hk
  have hsum : ∑ k ∈ S, f k = 0 := by
    refine Finset.sum_involution (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, hku⟩ := hs k hk
      have hc : ((2 * m - k : ℕ) : ZMod m) = -(k : ZMod m) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
      change (k : ZMod m) ^ (2 * m - 1) + (((2 * m - k : ℕ) : ZMod m)) ^ (2 * m - 1) = 0
      rw [hc, hodd.neg_pow, add_neg_cancel]
    · intro k _ hne he
      have hkm : k = m := by omega
      subst k
      exact hne (by simp [f, zero_pow hpos.ne'])
    · intro k hk
      obtain ⟨_, _⟩ := hs k hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      obtain ⟨_, _⟩ := hs k hk
      omega
  let A : ℕ := ∑ k ∈ S, k ^ (2 * m - 1)
  have hcast : (A : ZMod m) = 0 := by simpa only [A, Nat.cast_sum, Nat.cast_pow, f] using hsum
  have hA : A % m = 0 := by
    have h := (ZMod.natCast_eq_natCast_iff' A 0 m).mp (by simpa using hcast)
    simpa using h
  change A % (2 * m) = 2 * m - 1 at hEq
  have hmod := congrArg (fun a : ℕ => a % m) hEq
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2), hA] at hmod
  have hr : (2 * m - 1) % m = m - 1 := by
    rw [show 2 * m - 1 = (m - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

end AgohGiugaPrimalityDag.EvenCompositesGiugaRejectionEliminator
