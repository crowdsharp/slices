import Goldbach.Rung0JointScore

/-! Quantitative counts of clean witnesses on the certified finite range. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem even_deleted_score_le_count {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    deletedRichertScore N 1 (6+evenRho N) (evenLength N) (Real.log 1600) (19/10) ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hw (t : ℕ) (ht : t < evenLength N) := even_wheel (by omega : 28 ≤ N) he
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply explicit_deleted_score_le_count N 1 (6+evenRho N) (evenLength N) (by norm_num) hmax (even_shifted_window (by omega) he)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    simpa only [one_mul] using (show 0 < N-(6*t+(6+evenRho N)) by omega)
  · intro t ht
    simpa only [one_mul] using (hw t ht).2.2.2.2.2

theorem even_clean_count_lower {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    (1775/1000000 : ℝ)*((evenLength N : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hd := core_denominator_pos N (evenLength N) (by have := evenLength_at_million hN; omega)
  exact ((le_div_iff₀ hd).mp (even_deleted_score hN hmax he log1600_pos le_rfl (le_refl (19/10 : ℝ)))).trans
    (even_deleted_score_le_count hN hmax he)

theorem even_clean_count_ge {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    127 ≤ cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by
  have hd : (3/7 : ℝ) ≤ goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (166665 : ℝ) ≤ evenLength N := by exact_mod_cast evenLength_at_million hN
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ) ≤ 3/7) (by positivity : (0 : ℝ) ≤ evenLength N)
  have h := even_clean_count_lower hN hmax he
  have hlt : (126 : ℝ) < (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hnat : 126 < cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by exact_mod_cast hlt
  omega

theorem odd_deleted_score_le_count {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1) :
    deletedRichertScore N 2 (6+oddRho N) (oddLength N) (Real.log 1600) (19/10) ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hw (t : ℕ) (ht : t < oddLength N) := odd_wheel (by omega : 27 ≤ N) ho
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply explicit_deleted_score_le_count N 2 (6+oddRho N) (oddLength N) (by norm_num) hmax (odd_shifted_window (by omega) ho)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

theorem odd_clean_count_lower {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1) :
    (1775/1000000 : ℝ)*((oddLength N : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hd := core_denominator_pos N (oddLength N) (by have := oddLength_at_million hN; omega)
  exact ((le_div_iff₀ hd).mp (odd_deleted_score hN hmax ho log1600_pos le_rfl (le_refl (19/10 : ℝ)))).trans
    (odd_deleted_score_le_count hN hmax ho)

theorem odd_clean_count_ge {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1) :
    64 ≤ cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by
  have hd : (3/7 : ℝ) ≤ goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (83332 : ℝ) ≤ oddLength N := by exact_mod_cast oddLength_at_million hN
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ) ≤ 3/7) (by positivity : (0 : ℝ) ≤ oddLength N)
  have h := odd_clean_count_lower hN hmax ho
  have hlt : (63 : ℝ) < (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hnat : 63 < cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by exact_mod_cast hlt
  omega

end Rung0
end LogGridDP
end Goldbach
