import Goldbach.HundredBLogCaps
import Goldbach.HundredBScore

/-! Actual wheel counts on 40000000000<=N<=100000000000. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

theorem joint_count_lower (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 100000000000)
    (hc : c=1 ∨ c=2) (hL : 3333000000 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (3/500 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hd := core_denominator_pos N L (by omega)
  have hs := deleted_score_lower N c r L hN hmax hc hL
    (le_refl (51/50 : ℝ)) hw ha hb hcop
  exact ((le_div_iff₀ hd).mp hs).trans
    (explicit_deleted_score_le_count N c r L (by rcases hc with rfl | rfl <;> omega) hmax hw ha hb hcop)

theorem even_length_lower {N : ℕ} (hN : 40000000000 ≤ N) : 3333000000 ≤ evenLength N := by
  have h := evenLength_lower N
  omega

theorem even_clean_count_lower {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    (3/500 : ℝ)*((evenLength N : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hw (t : ℕ) (ht : t < evenLength N) := even_wheel (by omega : 28 ≤ N) he
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply joint_count_lower N 1 (6+evenRho N) (evenLength N) (by omega) hmax
    (Or.inl rfl) (even_length_lower hN) (even_shifted_window (by omega) he)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    simpa only [one_mul] using (show 0 < N-(6*t+(6+evenRho N)) by omega)
  · intro t ht
    simpa only [one_mul] using (hw t ht).2.2.2.2.2

theorem even_clean_count_ge {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    4276989 ≤ cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by
  have hd : (1215/5681 : ℝ) ≤ goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (3333000000 : ℝ) ≤ evenLength N := by exact_mod_cast even_length_lower hN
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ) ≤ 1215/5681) (Nat.cast_nonneg (evenLength N))
  have h := even_clean_count_lower hN hmax he
  have hlt : (4276988 : ℝ) < (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hnat : 4276988 < cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by exact_mod_cast hlt
  omega

theorem odd_length_lower {N : ℕ} (hN : 40000000000 ≤ N) : 3333000000 ≤ oddLength N := by
  have h := oddLength_lower N
  omega

theorem odd_clean_count_lower {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (ho : N%2=1) :
    (3/500 : ℝ)*((oddLength N : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hw (t : ℕ) (ht : t < oddLength N) := odd_wheel (by omega : 27 ≤ N) ho
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply joint_count_lower N 2 (6+oddRho N) (oddLength N) (by omega) hmax
    (Or.inr rfl) (odd_length_lower hN) (odd_shifted_window (by omega) ho)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

theorem odd_clean_count_ge {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (ho : N%2=1) :
    4276989 ≤ cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by
  have hd : (1215/5681 : ℝ) ≤ goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (3333000000 : ℝ) ≤ oddLength N := by exact_mod_cast odd_length_lower hN
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ) ≤ 1215/5681) (Nat.cast_nonneg (oddLength N))
  have h := odd_clean_count_lower hN hmax ho
  have hlt : (4276988 : ℝ) < (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hnat : 4276988 < cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by exact_mod_cast hlt
  omega

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
