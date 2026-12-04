import Goldbach.Rung0Inputs
import Goldbach.GridDensityTicks
import Goldbach.BuchstabNormalizedLower

/-! Prefix levels in the first rung cover their full products, so its
Buchstab main loss vanishes for every M. This is not the complete rung margin. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

def Wq (q : ℕ) : ℝ := (level Dnum (10^15) q : ℝ)

theorem first_prefixes : buchstabPrefix ∅ primes.toFinset 5 = ∅ ∧
    buchstabPrefix ∅ primes.toFinset 7 = {5} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem prefix_levels_full : ∀ q ∈ primes.toFinset,
    (primeProduct (buchstabPrefix ∅ primes.toFinset q) : ℝ) ≤ Wq q := by
  intro q hq
  have hq' : q = 5 ∨ q = 7 := by simpa [primes] using hq
  rcases hq' with rfl | rfl
  · rw [first_prefixes.1]
    unfold Wq
    rw [first_levels.1]
    norm_num [primeProduct]
  · rw [first_prefixes.2]
    unfold Wq
    rw [first_levels.2.1]
    norm_num [primeProduct]

theorem prefix_normalized_one : ∀ q ∈ primes.toFinset,
    LogDP.normalizedJ (buchstabPrefix ∅ primes.toFinset q) (Wq q) = 1 := by
  intro q hq
  apply normalized_full_product _ (prefix_levels_full q hq)
  intro p hp
  have h := buchstabPrefix_subset ∅ primes.toFinset q hp
  have h' : p ∈ primes := by simpa using h
  exact primes_valid p h'

theorem baseline_loss_zero : buchstabBaselineLoss ∅ primes.toFinset Wq = 0 := by
  apply buchstabBaselineLoss_full_level _ Wq prefix_levels_full
  simpa using primes_valid

theorem main_loss_zero (M : ℕ) : buchstabMainLoss M ∅ primes.toFinset Wq = 0 := by
  have hp : ∀ p ∈ (∅ : Finset ℕ) ∪ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have hw : ∀ q ∈ primes.toFinset, 1 ≤ Wq q := by
    intro q _
    change (1 : ℝ) ≤ (level Dnum (10^15) q : ℝ)
    exact_mod_cast level_ge_one Dnum (10^15) q
  apply le_antisymm _ (buchstabMainLoss_nonneg M hp Wq hw)
  have h := buchstabMainLoss_le_baseline M hp Wq hw
  rw [baseline_loss_zero,mul_zero] at h
  exact h

end Rung0
end LogGridDP
end Goldbach
