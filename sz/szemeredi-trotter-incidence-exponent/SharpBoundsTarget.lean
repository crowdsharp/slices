import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Szemerédi–Trotter Point–Line Incidence Exponent (I(P, L) ≪ (|P||L|)^C + |P| + |L|, C = 2/3) (`szemeredi-trotter-incidence-exponent`):
    Sharp exponent 2/3 in the Szemerédi–Trotter theorem, matched by integer grid constructions. -/
def target_pred (C : ℝ) : Prop :=
  (2 : ℝ) / 3 ≤ C ∧ ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ),
    ∀ (I : ℝ), 0 ≤ I → I ^ 3 ≤ 64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 →
      I ≤ K * (((n : ℝ) * (m : ℝ)) ^ C + (n : ℝ) + (m : ℝ))

end SharpBounds

namespace SharpBounds
private theorem crossingBound (e n m : ℝ) (he : 0 ≤ e) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (h : e ^ 3 ≤ 64 * n ^ 2 * m ^ 2) : e ≤ 4 * (n * m) ^ ((2 : ℝ) / 3) := by
  have hn0 : 0 ≤ n*m := mul_nonneg hn hm
  have hpow : ((n * m) ^ ((2 : ℝ)/3)) ^ 3 = (n*m)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn0]
    rw [show ((2 : ℝ)/3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ he (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, hpow]
  norm_num
  nlinarith only [h]

theorem target_bound : target_pred (2 / 3) := by
  refine ⟨le_rfl, 4, by norm_num, ?_⟩
  intro n m I hI h
  have hbound := crossingBound I n m hI (Nat.cast_nonneg _) (Nat.cast_nonneg _) h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  linarith only [hbound, hn, hm]
end SharpBounds

#print axioms SharpBounds.target_bound
