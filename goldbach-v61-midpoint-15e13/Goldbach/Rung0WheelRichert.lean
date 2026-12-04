import Goldbach.Rung0RichertScore

/-! Numerical Richert-score positivity for both actual manuscript wheels.
Square and common-factor deletions remain outside this score. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem even_Richert_score {N : ℕ} (hN : 1000000 ≤ N) (he : N%2=0)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : 1 ≤ K) :
    (87775/1000000 : ℝ) ≤ richertScore N 1 (6+evenRho N) (evenLength N) A K/
      ((evenLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hw (t : ℕ) (ht : t < evenLength N) := even_wheel (by omega : 28 ≤ N) he
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply numerical_score_lower N 1 (6+evenRho N) (evenLength N) (Or.inl rfl)
    (by have := evenLength_at_million hN; omega) hA hupper hK (even_shifted_window (by omega) he)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    simpa only [one_mul] using (show 0 < N-(6*t+(6+evenRho N)) by omega)
  · intro t ht
    simpa only [one_mul] using (hw t ht).2.2.2.2.2

theorem odd_Richert_score {N : ℕ} (hN : 1000000 ≤ N) (ho : N%2=1)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : 1 ≤ K) :
    (87775/1000000 : ℝ) ≤ richertScore N 2 (6+oddRho N) (oddLength N) A K/
      ((oddLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hw (t : ℕ) (ht : t < oddLength N) := odd_wheel (by omega : 27 ≤ N) ho
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply numerical_score_lower N 2 (6+oddRho N) (oddLength N) (Or.inr rfl)
    (by have := oddLength_at_million hN; omega) hA hupper hK (odd_shifted_window (by omega) ho)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

theorem even_Richert_score_pos {N : ℕ} (hN : 1000000 ≤ N) (he : N%2=0)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : 1 ≤ K) :
    0 < richertScore N 1 (6+evenRho N) (evenLength N) A K := by
  have hd := core_denominator_pos N (evenLength N) (by have := evenLength_at_million hN; omega)
  have h := (le_div_iff₀ hd).mp (even_Richert_score hN he hA hupper hK)
  exact (mul_pos (by norm_num : (0 : ℝ) < 87775/1000000) hd).trans_le h

theorem odd_Richert_score_pos {N : ℕ} (hN : 1000000 ≤ N) (ho : N%2=1)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : 1 ≤ K) :
    0 < richertScore N 2 (6+oddRho N) (oddLength N) A K := by
  have hd := core_denominator_pos N (oddLength N) (by have := oddLength_at_million hN; omega)
  have h := (le_div_iff₀ hd).mp (odd_Richert_score hN ho hA hupper hK)
  exact (mul_pos (by norm_num : (0 : ℝ) < 87775/1000000) hd).trans_le h

end Rung0
end LogGridDP
end Goldbach
