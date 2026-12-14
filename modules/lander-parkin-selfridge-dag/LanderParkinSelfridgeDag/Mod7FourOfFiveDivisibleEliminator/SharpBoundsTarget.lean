import LanderParkinSelfridgeDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace LanderParkinSelfridgeDag.Mod7FourOfFiveDivisibleEliminator


private def residue (x : ℕ) : ℕ := if 7∣x then 0 else 1
private lemma residue_bound (x : ℕ) : residue x ≤ 1 := by unfold residue; split <;> decide
private lemma residue_zero (x : ℕ) : residue x = 0 ↔ 7∣x := by
  by_cases h : 7∣x <;> simp [residue,h]
private lemma residue_complement (x : ℕ) : residue x + (if 7∣x then 1 else 0) = 1 := by
  by_cases h : 7∣x <;> simp [residue,h]
private lemma sixth (x : ℕ) : x^6 ≡ residue x [MOD 7] := by
  change x^6 % 7 = residue x % 7
  rw [Nat.pow_mod, Nat.mod_eq_of_lt (show residue x < 7 by have := residue_bound x; omega)]
  simp only [residue,Nat.dvd_iff_mod_eq_zero]
  have hb : x%7 < 7 := Nat.mod_lt _ (by decide)
  generalize x%7 = u at hb ⊢
  interval_cases u <;> decide

theorem mod7_4of5_lps_ok : LanderParkinSelfridgeDag.Specs.Mod7FourOfFiveDivisibleEliminatorSpec := by

  intro a₁ a₂ a₃ a₄ a₅ b h
  have hsum := (((((sixth a₁).add (sixth a₂)).add (sixth a₃)).add (sixth a₄)).add (sixth a₅)).symm
  have hsum' := hsum.trans (h ▸ sixth b)
  change (residue a₁ + residue a₂ + residue a₃ + residue a₄ + residue a₅)%7 =
    residue b % 7 at hsum'
  have hge : residue a₁ + residue a₂ + residue a₃ + residue a₄ + residue a₅ < 7 := by
    have h₁ := residue_bound a₁
    have h₂ := residue_bound a₂
    have h₃ := residue_bound a₃
    have h₄ := residue_bound a₄
    have h₅ := residue_bound a₅
    omega
  rw [Nat.mod_eq_of_lt hge, Nat.mod_eq_of_lt (by have := residue_bound b; omega)] at hsum'
  constructor
  · intro hb
    have hz : residue b = 0 := by simp [residue,hb]
    rw [hz] at hsum'
    exact ⟨(residue_zero _).mp (by omega), (residue_zero _).mp (by omega),
      (residue_zero _).mp (by omega), (residue_zero _).mp (by omega),
      (residue_zero _).mp (by omega)⟩
  · intro hb
    have h₁ := residue_complement a₁
    have h₂ := residue_complement a₂
    have h₃ := residue_complement a₃
    have h₄ := residue_complement a₄
    have h₅ := residue_complement a₅
    have ho : residue b = 1 := by simp [residue,hb]
    omega


end LanderParkinSelfridgeDag.Mod7FourOfFiveDivisibleEliminator
