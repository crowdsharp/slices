import BrocardRamanujanDag.Specs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace BrocardRamanujanDag.HalfShiftCoprimeSplitAdapter


theorem half_shift_coprime_split_ok : BrocardRamanujanDag.Specs.HalfShiftCoprimeSplitAdapterSpec := by
  intro n m hn hSq
  have hf : 24 ∣ Nat.factorial n := by
    rw [← (show Nat.factorial 4 = 24 from rfl)]
    exact Nat.factorial_dvd_factorial hn
  have hm : 5 ≤ m := by
    have hfLe : 24 ≤ Nat.factorial n := Nat.le_of_dvd (Nat.factorial_pos _) hf
    by_contra h
    have hm4 : m ≤ 4 := by omega
    have h4 : m^2 ≤ 4^2 := Nat.pow_le_pow_left hm4 _
    omega
  have hrem : m^2 % 2 = 1 := by
    obtain ⟨k,hk⟩ := hf
    rw [← hSq,hk]
    omega
  have hOdd : m % 2 = 1 := by
    rw [pow_two,Nat.mul_mod] at hrem
    by_contra h
    have hEven : m % 2 = 0 := by omega
    simp [hEven] at hrem
  let u := (m-1)/2
  have hLower : m = 2*u+1 := by dsimp [u]; omega
  have hUpper : (m+1)/2 = u+1 := by dsimp [u]; omega
  refine ⟨hm,hOdd,?_,?_⟩
  · rw [hUpper]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
  · change 4 * (u * ((m+1)/2)) = Nat.factorial n
    rw [hUpper]
    have hExpand : (2*u+1)^2 = 4*(u*(u+1))+1 := by ring
    rw [hLower,hExpand] at hSq
    omega


end BrocardRamanujanDag.HalfShiftCoprimeSplitAdapter
