import Goldbach.Cutoff20kTargets

/-! Refined deletion costs for the longer wheel windows above 40000000000. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

theorem relative_linear_error (M L : ℕ) (hL : 3333000000 ≤ L) :
    (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (17043/5555000000 : ℝ) := by
  have hd : (1215/5681 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M (fun p hp => (primes_valid p hp).2)
  have hden := mul_le_mul (by exact_mod_cast hL : (3333000000 : ℝ) ≤ L) hd
    (by norm_num : (0 : ℝ) ≤ 1215/5681) (Nat.cast_nonneg L)
  apply (div_le_div_of_nonneg_right (root_mass_upper M) (core_denominator_pos M L (by omega)).le).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2187)
    (by norm_num : (0 : ℝ) < 3333000000*(1215/5681)) hden).trans
  norm_num


theorem linear_cost (M L q k : ℕ) (hL : 3333000000 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      1/(q^k : ℕ)+(17043/5555000000 : ℝ) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  exact (capped_linear_normalized M L q k hp (by omega) hq W).trans
    (add_le_add_left (relative_linear_error M L hL) _)

theorem bare_cost (M L q k : ℕ) (hL : 3333000000 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (5681/1215 : ℝ)*(1/(q^k : ℕ)+1/3333000000) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  have hd : (1215/5681 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M hp
  have hi : (1 : ℝ)/(L : ℝ) ≤ 1/3333000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  apply (capped_bare_normalized M L q k hp (by omega) hq W).trans
  apply (div_le_div_of_nonneg_right (add_le_add_left hi _) (goldbachDensity_pos M hp).le).trans
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ 1/(q^k : ℕ)+1/3333000000) (by norm_num : (0 : ℝ) < 1215/5681) hd
  convert h using 1
  ring

theorem combined_cost (M L q k : ℕ) (hL : 3333000000 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      min (1/(q^k : ℕ)+(17043/5555000000 : ℝ)) ((5681/1215 : ℝ)*(1/(q^k : ℕ)+1/3333000000)) :=
  le_min (linear_cost M L q k hL hq W) (bare_cost M L q k hL hq W)

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
