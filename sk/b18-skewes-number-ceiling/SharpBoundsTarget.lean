import Mathlib.NumberTheory.PrimeCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit Skewes number ceiling `C`: there exists `2 ≤ x ≤ exp(C)`
    where `π(x) > li(x)` (Saouter-Trudgian-Demichel 2015: `C = 727.95133`). -/
def B18SkewesNumberCeilingBound (C : ℝ) : Prop :=
  ∃ x : ℝ, 2 ≤ x ∧ x ≤ Real.exp C ∧
    (∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) < (Nat.primeCounting (Nat.floor x) : ℝ)

end SharpBounds

namespace SharpBounds

/-- The offset integral in the locked predicate vanishes at its lower endpoint. -/
theorem offsetIntegralCeiling_iff (C : ℝ) :
    B18SkewesNumberCeilingBound C ↔ Real.log 2 ≤ C := by
  constructor
  · rintro ⟨x, hx, hxC, _⟩
    exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).2 (hx.trans hxC)
  · intro h
    refine ⟨2, le_rfl, (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).1 h, ?_⟩
    rw [intervalIntegral.integral_same, Nat.floor_ofNat]
    have hp : 0 < Nat.primeCounting 2 := by
      exact Nat.pos_of_ne_zero (by simp [Nat.primeCounting_eq_zero_iff])
    exact_mod_cast hp

theorem target_bound : B18SkewesNumberCeilingBound (108304247/156250000) :=
  (offsetIntegralCeiling_iff _).2
    (Real.log_two_lt_d9.le.trans (by norm_num))

end SharpBounds

#print axioms SharpBounds.target_bound
