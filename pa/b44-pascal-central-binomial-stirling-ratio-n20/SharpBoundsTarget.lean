import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Central Binomial Wallis–Stirling Factor C(40, 20) · √(20π) / 2⁴⁰ ≤ C (Strictly Below 1) (`C(40, 20) * sqrt(20 * pi) / 2^40 <= C  (1 -> sharp 0.993770137...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := ((Nat.choose 40 20 : ℕ) : ℝ) * Real.sqrt (20 * Real.pi) / ((2 ^ 40 : ℕ) : ℝ)
  u ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (99377013712463/100000000000000 : ℝ) := by
  have hb : Nat.choose 40 20 = 137846528820 := by rw [Nat.choose_eq_fast_choose]; decide
  unfold target_pred
  dsimp only
  rw [hb]
  apply (sq_le_sq₀ (by positivity) (by norm_num)).1
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  linarith [Real.pi_lt_d20]

end SharpBounds

#print axioms SharpBounds.target_bound
