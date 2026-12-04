import BrunTitchmarsh.FiniteSieveCertificates
import BrunTitchmarsh.OriginTransfer

/-! A conservative continuous-cell criterion with exact near-origin cost.
This does not assume concavity or certify the remaining finite cells. -/
namespace BrunTitchmarsh

theorem intervalPrimeCount_le_shifted_exact {x y W : ℝ} (hx : x ≤ W) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ intervalPrimeCount W y + (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show W ≤ W + y by linarith))
  have hn : Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ ≤
      (Nat.primeCounting ⌊W + y⌋₊ - Nat.primeCounting ⌊W⌋₊) + Nat.primeCounting ⌊W⌋₊ := by
    rw [Nat.sub_add_cancel hm]
    exact (Nat.sub_le _ _).trans
      (Nat.monotone_primeCounting (Nat.floor_mono (by linarith)))
  unfold intervalPrimeCount
  exact_mod_cast hn

theorem primeCounting_linear_all_origins {y W a b : ℝ} (hy : 0 ≤ y)
    (hfar : ∀ z : ℝ, W ≤ z → intervalPrimeCount z y ≤ a * y + b) (x : ℝ) :
    intervalPrimeCount x y ≤ a * y + b + (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
  by_cases hx : W ≤ x
  · exact (hfar x hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (intervalPrimeCount_le_shifted_exact (le_of_not_ge hx) hy).trans
      (add_le_add_right (hfar W le_rfl) _)

set_option maxRecDepth 4096 in
theorem primeCounting_70_exact : Nat.primeCounting 70 = 19 := by decide

end BrunTitchmarsh
