import BrunTitchmarsh.CompleteFiniteBridge
import BrunTitchmarsh.TightAnalyticAssembly

namespace SharpBounds.BTShiftY50
def HasAllIntervalBTShift (C : ℚ) : Prop :=
  ∀ (x y : ℝ), 0 ≤ x → 50 < y →
    ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) <
      2 * y / (Real.log y + (C : ℝ))
end SharpBounds.BTShiftY50

namespace SharpBounds.BTShiftY50

open BrunTitchmarsh

/-- The finite and analytic cases of the upstream all-length +2.4225 theorem. -/
theorem target_bound : HasAllIntervalBTShift (24225 / 10000) := by
  intro x y hx hy
  have h : intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
    by_cases h₀ : y ≤ 80000000000
    · exact primeCounting_24225_to_80000000000 hx hy h₀
    by_cases h₁ : y ≤ 58309200000000
    · exact primeCounting_complete_bridge (by linarith) h₁
    · exact primeCounting_24225_explicit_analytic_all_origins (by linarith)
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  have hshift : ((24225 / 10000 : ℚ) : ℝ) = (969 / 400 : ℝ) := by norm_num
  rw [hshift]
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using h

end SharpBounds.BTShiftY50

#print axioms SharpBounds.BTShiftY50.target_bound

theorem SharpBounds.target_bound : SharpBounds.BTShiftY50.HasAllIntervalBTShift (24225 / 10000) :=
  SharpBounds.BTShiftY50.target_bound

#print axioms SharpBounds.target_bound
