import BrunTitchmarsh.OptimalWeights
import BrunTitchmarsh.PrimeCounting

/-! Apply the optimized wheel bound to actual primes, retaining small primes exactly. -/
namespace BrunTitchmarsh
open Finset

theorem prime_factors_210_le (q : ℕ) (hq : q.Prime) (hd : q ∣ 210) : q ≤ 7 := by
  rw [show 210 = 2 * 3 * 5 * 7 by norm_num] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h)
  all_goals have hle := Nat.le_of_dvd (by norm_num) h
  all_goals omega

theorem prime_above_level_mem_sifted {W p : ℕ} (hW : 7 ≤ W) {x y : ℝ}
    (hx : 0 ≤ x) (hp : p ∈ primeInterval x y) (hpW : W < p) :
    p ∈ siftedSet (wheelInterval 210 x (x + y)) (sieveSupport 210 W) := by
  obtain ⟨hprime, hl, hu⟩ := mem_primeInterval.mp hp
  apply mem_filter.mpr
  constructor
  · rw [mem_wheelInterval hx (by linarith : 0 ≤ x + y)]
    exact ⟨hl, hu, prime_coprime_of_factors_le hprime prime_factors_210_le (by omega)⟩
  · intro d hd hdp
    have hdW := (mem_sieveSupport.mp hd).1
    rcases (Nat.dvd_prime hprime).mp hdp with h | h
    · exact h
    · omega

theorem primeInterval_card_le_sifted_add_small {W : ℕ} (hW : 7 ≤ W) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (primeInterval x y).card ≤
      (siftedSet (wheelInterval 210 x (x + y)) (sieveSupport 210 W)).card +
        ((primeInterval x y).filter (fun p => p ≤ W)).card := by
  classical
  have hs : (primeInterval x y).filter (fun p => ¬p ≤ W) ⊆
      siftedSet (wheelInterval 210 x (x + y)) (sieveSupport 210 W) := by
    intro p hp
    obtain ⟨hp, hgt⟩ := mem_filter.mp hp
    exact prime_above_level_mem_sifted hW hx hp (by omega)
  have hc := card_le_card hs
  have he := filter_card_add_filter_neg_card_eq_card (s := primeInterval x y) (fun p => p ≤ W)
  omega

/-- Explicit prime-counting bound with the small-prime contribution retained. -/
theorem primeInterval_selberg_bound {W : ℕ} (hW : 7 ≤ W) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((primeInterval x y).card : ℝ) ≤
      (8 : ℝ) / 35 * y / selbergJ (sieveSupport 210 W) +
        (106 : ℝ) / 35 *
          (sieveUpsilon (sieveSupport 210 W) / selbergJ (sieveSupport 210 W)) ^ 2 +
        (((primeInterval x y).filter (fun p => p ≤ W)).card : ℝ) := by
  have hc := primeInterval_card_le_sifted_add_small hW hx hy
  have hc' : ((primeInterval x y).card : ℝ) ≤
      ((siftedSet (wheelInterval 210 x (x + y)) (sieveSupport 210 W)).card : ℝ) +
        (((primeInterval x y).filter (fun p => p ≤ W)).card : ℝ) := by exact_mod_cast hc
  exact hc'.trans (add_le_add_right (optimized_wheel210_bound (by omega) hx hy) _)

theorem primeInterval_selberg_bound_of_level_le_origin {W : ℕ} (hW : 7 ≤ W) {x y : ℝ}
    (hx : (W : ℝ) ≤ x) (hy : 0 ≤ y) :
    ((primeInterval x y).card : ℝ) ≤
      (8 : ℝ) / 35 * y / selbergJ (sieveSupport 210 W) +
        (106 : ℝ) / 35 *
          (sieveUpsilon (sieveSupport 210 W) / selbergJ (sieveSupport 210 W)) ^ 2 := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg W).trans hx
  have hempty : (primeInterval x y).filter (fun p => p ≤ W) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp, hpW⟩ := mem_filter.mp hp
    have hl := (mem_primeInterval.mp hp).2.1
    have hpW' : (p : ℝ) ≤ W := by exact_mod_cast hpW
    linarith
  simpa only [hempty, card_empty, Nat.cast_zero, add_zero] using primeInterval_selberg_bound hW hx0 hy

/-- The canonical π-difference form directly usable in the numerical bridge. -/
theorem primeCounting_selberg_bound {W : ℕ} (hW : 7 ≤ W) {x y : ℝ}
    (hx : (W : ℝ) ≤ x) (hy : 0 ≤ y) :
    ((Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≤
      (8 : ℝ) / 35 * y / selbergJ (sieveSupport 210 W) +
        (106 : ℝ) / 35 *
          (sieveUpsilon (sieveSupport 210 W) / selbergJ (sieveSupport 210 W)) ^ 2 := by
  rw [← primeInterval_card_eq_primeCounting_sub ((Nat.cast_nonneg W).trans hx) hy]
  exact primeInterval_selberg_bound_of_level_le_origin hW hx hy

end BrunTitchmarsh
