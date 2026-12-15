import MahlerZNumbersDag.Specs
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum.Core

open scoped Classical

namespace MahlerZNumbersDag.OpenUnitIntervalCompleteMahlerEliminator


theorem unit_interval_no_znum_ok : MahlerZNumbersDag.Specs.OpenUnitIntervalCompleteMahlerEliminatorSpec := by
  intro x hx hx1
  classical
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ≤ x * (3 / 2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / x)
      (by norm_num : (1 : ℝ) < 3 / 2)
    have hmul := ((div_lt_iff₀ hx).mp hn).le
    exact ⟨n, by simpa only [mul_comm] using hmul⟩
  have hn := Nat.find_spec hex
  have hlt : x * (3 / 2 : ℝ) ^ Nat.find hex < 1 := by
    cases h : Nat.find hex with
    | zero => simpa using hx1
    | succ k =>
      have hk : k < Nat.find hex := h ▸ Nat.lt_succ_self k
      have hprev : x * (3 / 2 : ℝ) ^ k < 1 / 2 :=
        lt_of_not_ge (Nat.find_min hex hk)
      rw [pow_succ, ← mul_assoc]
      exact (mul_lt_mul_of_pos_right hprev (by norm_num)).trans (by norm_num)
  refine ⟨Nat.find hex, ?_⟩
  rw [Int.fract_eq_self.mpr ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hn, hlt⟩]
  exact hn

end MahlerZNumbersDag.OpenUnitIntervalCompleteMahlerEliminator
