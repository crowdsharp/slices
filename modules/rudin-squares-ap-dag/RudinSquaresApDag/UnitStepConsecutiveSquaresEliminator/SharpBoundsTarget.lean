import RudinSquaresApDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace RudinSquaresApDag.UnitStepConsecutiveSquaresEliminator

open Specs

theorem unit_step_squares_ap_ok : UnitStepConsecutiveSquaresEliminatorSpec := by
  classical
  intro N a hN
  let S := (Finset.range N).filter fun k : ℕ => ∃ z : ℤ, a + ((k + 1 : ℕ) : ℤ) = z ^ 2
  have hSCount : apSquareCount N a 1 = S.card := by
    unfold apSquareCount S
    simp only [mul_one]
  rw [hSCount]
  by_cases hS : S.Nonempty
  · have hroot_exists (j : S) : ∃ r : ℕ, a + ((j.val + 1 : ℕ) : ℤ) = (r : ℤ) ^ 2 := by
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp j.property).2
      refine ⟨z.natAbs, ?_⟩
      rw [hz, ← Int.natCast_pow, ← Int.natAbs_pow, Int.natCast_natAbs, abs_of_nonneg (sq_nonneg z)]
    let root (j : S) : ℕ := Classical.choose (hroot_exists j)
    have hroot (j : S) : a + ((j.val + 1 : ℕ) : ℤ) = (root j : ℤ) ^ 2 :=
      Classical.choose_spec (hroot_exists j)
    have hinj : Function.Injective root := by
      intro i j h
      apply Subtype.ext
      have hi := hroot i
      rw [h] at hi
      have hj := hroot j
      omega
    let R := S.attach.image root
    have hR : R.Nonempty := by
      obtain ⟨j, hj⟩ := hS
      exact ⟨root ⟨j, hj⟩, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
    let lo := R.min' hR
    let hi := R.max' hR
    have hilo : lo ≤ hi := Finset.min'_le_max' R hR
    have hrange : R ⊆ Finset.Icc lo hi :=
      fun x hx => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have hcard : R.card = S.card :=
      (Finset.card_image_of_injective S.attach hinj).trans Finset.card_attach
    have hsize := Finset.card_le_card hrange
    rw [hcard, Nat.card_Icc] at hsize
    have hsize' : S.card + lo ≤ hi + 1 := by omega
    obtain ⟨i, _, hlow⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
    obtain ⟨j, _, hhigh⟩ := Finset.mem_image.mp (Finset.max'_mem R hR)
    have hsq : (hi : ℤ) ^ 2 - (lo : ℤ) ^ 2 ≤ (N : ℤ) := by
      rw [← show root i = lo from hlow, ← show root j = hi from hhigh, ← hroot i, ← hroot j]
      have hj := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
      omega
    have hsq' : (hi : ℝ) ^ 2 - (lo : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hsq
    have hdiff : 0 ≤ (hi : ℝ) - (lo : ℝ) := sub_nonneg.mpr (by exact_mod_cast hilo)
    have hmul := mul_nonneg hdiff (Nat.cast_nonneg (α := ℝ) lo)
    have hsqrt : (hi : ℝ) - (lo : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hsq', hmul])
    have hcast : (S.card : ℝ) + (lo : ℝ) ≤ (hi : ℝ) + 1 := by exact_mod_cast hsize'
    have hone : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    linarith only [hcast, hsqrt, hone]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa only [Finset.card_empty, Nat.cast_zero] using
      mul_nonneg (show (0 : ℝ) ≤ 2 by positivity) (Real.sqrt_nonneg (N : ℝ))

#print axioms unit_step_squares_ap_ok

end RudinSquaresApDag.UnitStepConsecutiveSquaresEliminator
