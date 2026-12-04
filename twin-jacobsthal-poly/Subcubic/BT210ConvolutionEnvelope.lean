import Subcubic.BT210EulerTail
import Subcubic.BT210SquarefreeBounds
import BrunTitchmarsh.Upsilon210Certified

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem euler210_small_product (s : Finset ℕ)
    (hs : ∀ n ∈ s, n.Prime ∧ n ≤ 2100 ∧ n.Coprime 210) :
    (∏ n ∈ s, halfEulerFactor n) ≤ (3 / 2 : ℝ) := by
  apply BrunTitchmarsh.euler210_small_product <;> assumption

theorem euler210_finite_product (s : Finset Nat.Primes) :
    (∏ p ∈ s, if (p : ℕ).Coprime 210 then halfEulerFactor p else 1) ≤ (175 / 114 : ℝ) := by
  apply BrunTitchmarsh.euler210_finite_product <;> assumption

theorem convolutionHalfMass_210_le : convolutionHalfMass 210 ≤ (175 / 114 : ℝ) := by
  apply BrunTitchmarsh.convolutionHalfMass_210_le <;> assumption

theorem upsilonDensity_210 : upsilonDensity 210 = 756 / (325 * Real.pi ^ 2) := by
  apply BrunTitchmarsh.upsilonDensity_210 <;> assumption

theorem upsilonSum_210_error_certified {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤ (11949 / 10000 : ℝ) * Real.sqrt W := by
  apply BrunTitchmarsh.upsilonSum_210_error_certified <;> assumption

theorem upsilonSum_210_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤ (11973 / 10000 : ℝ) * Real.sqrt W := by
  apply BrunTitchmarsh.upsilonSum_210_error_manuscript <;> assumption

theorem upsilonSum_210_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - (756 / (325 * Real.pi ^ 2)) * W| ≤
      (11949 / 10000 : ℝ) * Real.sqrt W := by
  apply BrunTitchmarsh.upsilonSum_210_explicit_bound <;> assumption

end Subcubic.Wheel210.BT
