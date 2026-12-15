import FermatNumbersSquarefreeDag.Specs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

open scoped Classical

namespace FermatNumbersSquarefreeDag.EulerLucasOrderDivisibilityAdapter


theorem euler_lucas_order_fermat_ok : FermatNumbersSquarefreeDag.Specs.EulerLucasOrderDivisibilityAdapterSpec := by
  intro m p hp hdiv
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : (2 : ZMod p)^(2^m : ℕ) + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (2^(2^m)+1) p).mpr hdiv
    push_cast at hc
    exact hc
  have hne2 : p ≠ 2 := by
    intro he
    subst p
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_pow (pow_ne_zero m (by decide)), zero_add] at hcast
    exact one_ne_zero hcast
  have hge : 3 ≤ p := by have := hp.two_le; omega
  have ht : (2 : ZMod p) ≠ 0 := by
    intro hz
    have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hneg : (2 : ZMod p)^(2^m : ℕ) = -1 := by
    calc
      _ = ((2 : ZMod p)^(2^m : ℕ) + 1) - 1 := (add_sub_cancel_right _ _).symm
      _ = -1 := by rw [hcast, zero_sub]
  have hnot : ¬ (2 : ZMod p)^(2^m : ℕ) = 1 := by
    intro he
    rw [he, one_add_one_eq_two] at hcast
    exact ht hcast
  have hone : (2 : ZMod p)^(2^(m+1) : ℕ) = 1 := by
    rw [Nat.pow_succ, pow_mul, hneg]
    simp
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf (2 : ZMod p) = 2^(m+1) := orderOf_eq_prime_pow hnot hone
  exact ⟨hge, horder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht)⟩

end FermatNumbersSquarefreeDag.EulerLucasOrderDivisibilityAdapter
