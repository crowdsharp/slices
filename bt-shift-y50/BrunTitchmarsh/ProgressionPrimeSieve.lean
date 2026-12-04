import BrunTitchmarsh.ProgressionSelberg
import BrunTitchmarsh.ProgressionPrimeCounting
import BrunTitchmarsh.PrimeSieve

/-! Apply the progression sieve to primes, keeping the exact small-prime correction. -/
namespace BrunTitchmarsh
open Finset

theorem progression_prime_above_level_mem_sifted {k Q W p : ℕ}
    (hQW : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ W) {a : ℤ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ∈ progressionPrimeInterval k a x y) (hpW : W < p) :
    p ∈ siftedSet (progressionWheelInterval Q k a x y) (sieveSupport (k*Q) W) := by
  obtain ⟨hprime,hl,hu,ha⟩ := mem_progressionPrimeInterval.mp hp
  apply mem_filter.mpr
  constructor
  · rw [mem_progressionWheelInterval hx hy]
    exact ⟨hl,hu,prime_coprime_of_factors_le hprime hQW hpW,ha⟩
  · intro d hd hdp
    have hdW := (mem_sieveSupport.mp hd).1
    rcases (Nat.dvd_prime hprime).mp hdp with h | h
    · exact h
    · omega

theorem progressionPrimeInterval_card_le_sifted_add_small {k Q W : ℕ}
    (hQW : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ W) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (progressionPrimeInterval k a x y).card ≤
      (siftedSet (progressionWheelInterval Q k a x y) (sieveSupport (k*Q) W)).card +
        ((progressionPrimeInterval k a x y).filter (fun p => p ≤ W)).card := by
  have hs : (progressionPrimeInterval k a x y).filter (fun p => ¬p ≤ W) ⊆
      siftedSet (progressionWheelInterval Q k a x y) (sieveSupport (k*Q) W) := by
    intro p hp
    obtain ⟨hp,hgt⟩ := mem_filter.mp hp
    exact progression_prime_above_level_mem_sifted hQW hx hy hp (by omega)
  have hc := card_le_card hs
  have he := filter_card_add_filter_neg_card_eq_card (s := progressionPrimeInterval k a x y)
    (fun p => p ≤ W)
  omega

theorem progressionPrimeCount_selberg_bound {k Q W : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hQk : Q.Coprime k) (hW : 1 ≤ W) (hQW : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤
      (density Q*y/k)/selbergJ (sieveSupport (k*Q) W) +
        wheelRhoReal Q*(sieveUpsilon (sieveSupport (k*Q) W)/selbergJ (sieveSupport (k*Q) W))^2 +
        (((progressionPrimeInterval k a x y).filter (fun p => p ≤ W)).card : ℝ) := by
  have hc := progressionPrimeInterval_card_le_sifted_add_small (k := k) hQW a hx hy
  have hc' : progressionPrimeCount k a x y ≤
      ((siftedSet (progressionWheelInterval Q k a x y) (sieveSupport (k*Q) W)).card : ℝ) +
        (((progressionPrimeInterval k a x y).filter (fun p => p ≤ W)).card : ℝ) := by
    unfold progressionPrimeCount
    exact_mod_cast hc
  exact hc'.trans (add_le_add_right (progression_sieveSupport_bound hk hQ hQk hW a hx hy) _)

theorem progressionWheel_prime_factors_le (k q : ℕ) (hq : q.Prime)
    (hd : q ∣ progressionWheel k) : q ≤ 7 :=
  prime_factors_210_le q hq (hd.trans (progressionWheel_dvd k))

theorem progressionPrimeCount_wheel_bound {k W : ℕ} (hk : 0 < k) (hW : 7 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y ≤
      (density (progressionWheel k)*y/k)/selbergJ (sieveSupport (progressionModulus k) W) +
        wheelRhoReal (progressionWheel k)*
          (sieveUpsilon (sieveSupport (progressionModulus k) W)/
            selbergJ (sieveSupport (progressionModulus k) W))^2 +
        (((progressionPrimeInterval k a x y).filter (fun p => p ≤ W)).card : ℝ) := by
  rw [progressionModulus_eq]
  exact progressionPrimeCount_selberg_bound hk (progressionWheel_pos k) (progressionWheel_coprime hk)
    (by omega) (fun q hq hd => (progressionWheel_prime_factors_le k q hq hd).trans hW) a hx hy

end BrunTitchmarsh
