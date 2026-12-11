import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

def pareto_pred (log10x0 C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ x : ℝ, (10 : ℝ) ^ log10x0 ≤ x → 2 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / C

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (0) (1) := by
  refine ⟨le_rfl, ?_⟩
  intro x _ hx
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr (by
    norm_num
    linarith)
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.floor x) (by omega)
  refine ⟨p, hp, (Nat.floor_lt hx0).mp hgt, ?_⟩
  have he : (p : ℝ) ≤ 2 * (Nat.floor x : ℝ) := by exact_mod_cast hle
  have hf := Nat.floor_le hx0
  simpa only [div_one, two_mul] using he.trans (mul_le_mul_of_nonneg_left hf (by norm_num))

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
