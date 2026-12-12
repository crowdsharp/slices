import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hall's conjecture effective lower exponent `θ`:
    for every `ε > 0`, there exists `c > 0` such that for all integers `x ≥ 1, y` with `x³ ≠ y²`,
    `|x³ - y²| ≥ c * x^(θ - ε)` (effective known: `θ = 0`; Hall's conjecture: `θ = 1/2`). -/
def DiophHallConjectureExpBound (θ : ℝ) : Prop :=
  0 ≤ θ ∧
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (x : ℕ) (y : ℤ), 1 ≤ x → (x : ℤ) ^ 3 ≠ y ^ 2 →
    c * (x : ℝ) ^ (θ - ε) ≤ (|(x : ℤ) ^ 3 - y ^ 2| : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : DiophHallConjectureExpBound (0) := by
  refine ⟨le_rfl, fun ε hε => ⟨1,zero_lt_one,?_⟩⟩
  intro x y hx hne
  have habs : 1 ≤ ((Int.natAbs ((x:ℤ)^3-y^2):ℕ):ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Nat.cast_natAbs] at habs
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos
    (show (1:ℝ) ≤ x by exact_mod_cast hx)
    (show (0:ℝ)-ε ≤ 0 by linarith)
  simpa only [one_mul,Int.cast_abs,Int.cast_sub,Int.cast_pow] using hpow.trans habs

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
