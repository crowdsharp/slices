import NormalNumbersPiDag.Specs
import Mathlib.Tactic.Linarith

namespace NormalNumbersPiDag.AboveHalfEpsilonPiBitEliminator
open Specs

theorem above_half_eps_pi_bit_ok : AboveHalfEpsilonPiBitEliminatorSpec := by
  classical
  intro ε hε N hN
  let s := (Finset.Icc 1 N).filter (fun k => Nat.floor ((2 : ℝ) ^ k * Real.pi) % 2 = 1)
  have hs : s.card ≤ N := by
    simpa [Nat.card_Icc] using Finset.card_filter_le
      (s := Finset.Icc (1 : ℕ) N) (p := fun k => Nat.floor ((2 : ℝ) ^ k * Real.pi) % 2 = 1)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  change |(s.card : ℝ) / (N : ℝ) - 1 / 2| < ε
  have h₀ : 0 ≤ (s.card : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have h₁ : (s.card : ℝ) / N ≤ 1 := (div_le_one₀ hn).2 (by exact_mod_cast hs)
  exact abs_lt.mpr ⟨by linarith only [h₀,hε], by linarith only [h₁,hε]⟩

#print axioms above_half_eps_pi_bit_ok
end NormalNumbersPiDag.AboveHalfEpsilonPiBitEliminator
