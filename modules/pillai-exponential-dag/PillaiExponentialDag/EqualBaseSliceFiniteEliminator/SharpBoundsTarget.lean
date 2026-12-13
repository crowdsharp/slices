import PillaiExponentialDag.Specs
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace PillaiExponentialDag.EqualBaseSliceFiniteEliminator


theorem equal_base_pillai_ok : PillaiExponentialDag.Specs.EqualBaseSliceFiniteEliminatorSpec := by
  intro c hc
  let J := Set.Icc 0 (2*c)
  have hJ : Set.Finite J := Set.finite_Icc _ _
  refine ((hJ.prod (hJ.prod (hJ.prod hJ)))).subset ?_
  rintro ⟨a,b,x,y⟩ ⟨⟨ha,hb,hx,hy,he⟩, hab⟩
  change a = b at hab
  subst b
  change 2 ≤ a at ha
  change 2 ≤ x at hx
  change 2 ≤ y at hy
  change a^x = a^y+c at he
  have hyx : y < x := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by omega : 0 < a) h
    omega
  have hmul := Nat.mul_le_mul_left (a^y) ha
  have hsucc := Nat.pow_le_pow_right (by omega : 0 < a) (show y+1 ≤ x by omega)
  rw [Nat.pow_succ] at hsucc
  have hyc : a^y ≤ c := by omega
  have hxc : a^x ≤ 2*c := by omega
  have hac : a ≤ 2*c := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ x by omega)
    simpa using hh.trans hxc
  have hxp : x ≤ a^x := by
    have hpow := Nat.pow_le_pow_left ha x
    have hp := Nat.lt_two_pow_self (n := x)
    omega
  change (0 ≤ a ∧ a ≤ 2*c) ∧ (0 ≤ a ∧ a ≤ 2*c) ∧
    (0 ≤ x ∧ x ≤ 2*c) ∧ (0 ≤ y ∧ y ≤ 2*c)
  exact ⟨⟨Nat.zero_le _, hac⟩, ⟨Nat.zero_le _, hac⟩, ⟨Nat.zero_le _, by omega⟩,
    ⟨Nat.zero_le _, by omega⟩⟩

end PillaiExponentialDag.EqualBaseSliceFiniteEliminator
