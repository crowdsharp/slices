import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Halley's method on `f(x) = x^2 - 1` at `x = 1 + ε` satisfies `|x₁ - 1| ≤ ε ^ C` for all `0 < ε ≤ 1/2` (exact supremum `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    let x := 1 + ε
    let f := x ^ 2 - 1
    let fp := 2 * x
    let fpp := (2 : ℝ)
    let x1 := x - 2 * f * fp / (2 * fp ^ 2 - f * fpp)
    |x1 - 1| ≤ Real.rpow ε C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (3) := by
  intro ε hε hε'
  dsimp
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hd : 0 < 3*(1+ε)^2+1 := by positivity
  have he : 2*(2*(1+ε))^2-((1+ε)^2-1)*2 = 2*(3*(1+ε)^2+1) := by ring
  have hid : 1+ε - 2*((1+ε)^2-1)*(2*(1+ε)) /
      (2*(2*(1+ε))^2-((1+ε)^2-1)*2) - 1 = ε^3/(3*(1+ε)^2+1) := by
    rw [he]
    field_simp [hd.ne'] <;> ring
  rw [hid, abs_of_nonneg (by positivity), div_le_iff₀ hd]
  calc
    ε^3 = ε^3*1 := (mul_one _).symm
    _ ≤ ε^3*(3*(1+ε)^2+1) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1+ε)]) (by positivity)

end SharpBounds

#print axioms SharpBounds.target_bound
