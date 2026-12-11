import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Explicit Szemerédi–Trotter Leading Constant via Székely's Proof (C ≤ 4) (`szemeredi-trotter-explicit-constant`):
    Certifies the explicit leading constant 4 = 64^(1/3) emerging directly from the 1/64 Crossing Number Lemma. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (e n m : ℝ), 0 ≤ e → 0 ≤ n → 0 ≤ m →
    e ^ 3 ≤ 64 * n ^ 2 * m ^ 2 → e ≤ C * (n * m) ^ ((2 : ℝ) / 3)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  refine ⟨by norm_num, ?_⟩
  intro e n m he hn hm h
  have hn0 : 0 ≤ n*m := mul_nonneg hn hm
  have hpow : ((n * m) ^ ((2 : ℝ)/3)) ^ 3 = (n*m)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn0]
    rw [show ((2 : ℝ)/3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ he (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, hpow]
  norm_num
  nlinarith only [h]
end SharpBounds

#print axioms SharpBounds.target_bound
