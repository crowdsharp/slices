import Goldbach.Rung0DeletedScore

/-! Positive score after square and common-factor penalties for both wheels.
The logarithmic cap conditions for target extraction remain separate. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem even_deleted_score {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K) :
    (1775/1000000 : ℝ) ≤ deletedRichertScore N 1 (6+evenRho N) (evenLength N) A K/
      ((evenLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hw (t : ℕ) (ht : t < evenLength N) := even_wheel (by omega : 28 ≤ N) he
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply deleted_score_lower N 1 (6+evenRho N) (evenLength N) (by omega) hmax (Or.inl rfl)
    (by have := evenLength_at_million hN; omega) hA hupper hK (even_shifted_window (by omega) he)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    simpa only [one_mul] using (show 0 < N-(6*t+(6+evenRho N)) by omega)
  · intro t ht
    simpa only [one_mul] using (hw t ht).2.2.2.2.2

theorem odd_deleted_score {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K) :
    (1775/1000000 : ℝ) ≤ deletedRichertScore N 2 (6+oddRho N) (oddLength N) A K/
      ((oddLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hw (t : ℕ) (ht : t < oddLength N) := odd_wheel (by omega : 27 ≤ N) ho
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply deleted_score_lower N 2 (6+oddRho N) (oddLength N) (by omega) hmax (Or.inr rfl)
    (by have := oddLength_at_million hN; omega) hA hupper hK (odd_shifted_window (by omega) ho)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

theorem even_deleted_score_pos {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K) :
    0 < deletedRichertScore N 1 (6+evenRho N) (evenLength N) A K := by
  have hd := core_denominator_pos N (evenLength N) (by have := evenLength_at_million hN; omega)
  have h := (le_div_iff₀ hd).mp (even_deleted_score hN hmax he hA hupper hK)
  exact (mul_pos (by norm_num : (0 : ℝ) < 1775/1000000) hd).trans_le h

theorem odd_deleted_score_pos {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K) :
    0 < deletedRichertScore N 2 (6+oddRho N) (oddLength N) A K := by
  have hd := core_denominator_pos N (oddLength N) (by have := oddLength_at_million hN; omega)
  have h := (le_div_iff₀ hd).mp (odd_deleted_score hN hmax ho hA hupper hK)
  exact (mul_pos (by norm_num : (0 : ℝ) < 1775/1000000) hd).trans_le h

end Rung0
end LogGridDP
end Goldbach
