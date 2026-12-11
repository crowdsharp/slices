import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Székely Crossing-Lemma Rearrangement (e³ / (64 n²) ≤ m² ⟹ e ≤ 4 (n m)^(2/3)) (`lemma-szemeredi-trotter-crossing-algebra`):
    Proves the exact cube-root algebraic extraction turning the Crossing Lemma into the 4 (nm)^(2/3) Szemerédi–Trotter term. -/
def lemma_szemeredi_trotter_crossing_algebra_spec : Prop :=
  ∀ (e n m : ℝ), 0 ≤ e → 0 ≤ n → 0 ≤ m →
    e ^ 3 ≤ 64 * n ^ 2 * m ^ 2 → e ≤ 4 * (n * m) ^ ((2 : ℝ) / 3)

theorem target_lemma : lemma_szemeredi_trotter_crossing_algebra_spec := by
  intro e n m he hn hm h
  have hn0 : 0 ≤ n*m := mul_nonneg hn hm
  have hpow : ((n * m) ^ ((2 : ℝ)/3)) ^ 3 = (n*m)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn0]
    rw [show ((2 : ℝ)/3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ he (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, hpow]
  norm_num
  nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
