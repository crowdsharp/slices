import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

def pareto_pred (log10x0 delta : ℝ) : Prop :=
  0 < delta ∧ ∀ x : ℝ, (10 : ℝ) ^ log10x0 ≤ x → 2 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + delta) * x

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem realBertrand (x : ℝ) (hx : 1 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  have hp₁ : (⌊x⌋₊:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast hlt
  have hp₂ : (p:ℝ) ≤ 2*(⌊x⌋₊:ℝ) := by exact_mod_cast hle
  exact ⟨p,hp,(Nat.lt_floor_add_one x).trans_le hp₁,
    hp₂.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))⟩

theorem target_point : pareto_pred (0 : ℝ) (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro x hx _
  have h : 1 ≤ x := by simpa only [Real.rpow_zero] using hx
  simpa only [show (1:ℝ)+1=2 by norm_num] using realBertrand x h

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
