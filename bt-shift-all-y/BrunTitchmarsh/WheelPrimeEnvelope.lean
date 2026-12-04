import BrunTitchmarsh.Wheel30030
import BrunTitchmarsh.RealLevelSieve

/-! Count the exceptional small primes separately from a wheel interval. -/
namespace BrunTitchmarsh
open Finset

theorem primeInterval_card_le_wheel_add_small {Q r : ℕ} {x y : ℝ}
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx : 0 ≤ x) :
    (primeInterval x y).card ≤ (wheelInterval Q x (x + y)).card + (primesLE r).card := by
  classical
  have hgood : (primeInterval x y).filter (fun p => ¬p ≤ r) ⊆ wheelInterval Q x (x + y) := by
    intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    obtain ⟨hprime, hl, hu⟩ := mem_primeInterval.mp hp
    rw [mem_wheelInterval hx (by linarith)]
    exact ⟨hl, hu, prime_coprime_of_factors_le hprime hfactors (by omega)⟩
  have hsmall : (primeInterval x y).filter (fun p => p ≤ r) ⊆ primesLE r := by
    intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    exact mem_primesLE.mpr ⟨hpr, (mem_primeInterval.mp hp).1⟩
  have h₁ := card_le_card hgood
  have h₂ := card_le_card hsmall
  have he := filter_card_add_filter_neg_card_eq_card (s := primeInterval x y) (fun p => p ≤ r)
  omega

theorem primeCounting_le_wheel_add_small {Q r : ℕ} {x y : ℝ}
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ realCount Q (x + y) - realCount Q x + Nat.primeCounting r := by
  have h := primeInterval_card_le_wheel_add_small (y := y) hfactors hx
  rw [primeInterval_card_eq_primeCounting_sub hx hy, primesLE_card] at h
  have hr : intervalPrimeCount x y ≤ ((wheelInterval Q x (x + y)).card : ℝ) + Nat.primeCounting r := by
    unfold intervalPrimeCount
    exact_mod_cast h
  rwa [wheelInterval_card (by linarith : x ≤ x + y)] at hr

theorem primeCounting_wheel_linear {Q r : ℕ} {ρ x y : ℝ}
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r)
    (herror : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |intervalError Q a b| ≤ ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ density Q * y + ρ + Nat.primeCounting r := by
  have hp := primeCounting_le_wheel_add_small hfactors hx hy
  have he := (abs_le.mp (herror x (x + y) hx (by linarith))).2
  unfold intervalError at he
  linarith

theorem primeCounting_wheel210_all_origins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (8 / 35 : ℝ) * y + 246 / 35 := by
  have herror : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |intervalError 210 a b| ≤ (106 / 35 : ℝ) := by
    intro a b ha hb
    simpa only [intervalError, density_210] using (real_interval_discrepancy_210 ha hb).le
  have h := primeCounting_wheel_linear prime_factors_210_le herror hx hy
  have hpi : Nat.primeCounting 7 = 4 := by decide
  norm_num only [density_210, hpi, Nat.cast_ofNat] at h
  linarith

theorem primeCounting_wheel30030_all_origins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (192 / 1001 : ℝ) * y + 13108 / 1001 := by
  have h := primeCounting_wheel_linear prime_factors_30030_le
    (fun _ _ ha hb => (interval_discrepancy_30030 ha hb).le) hx hy
  have hpi : Nat.primeCounting 13 = 6 := by decide
  norm_num only [density_30030, hpi, Nat.cast_ofNat] at h
  linarith

end BrunTitchmarsh
