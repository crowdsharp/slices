import TwinJacobsthal.ContourSummation

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

/-- Exactly the primes in [5,x), with a strict real upper endpoint. -/
def contourPrimeSupport (x : ℝ) : Finset ℕ :=
  (contourBelow x).filter (fun p => p.Prime ∧ 5≤p)
def contourPrimorial (x : ℝ) : ℕ := ∏ p∈contourPrimeSupport x,p

theorem mem_contourPrimeSupport {p : ℕ} {x : ℝ} :
    p∈contourPrimeSupport x ↔ p.Prime ∧ 5≤p ∧ (p:ℝ)<x := by
  simp only [contourPrimeSupport,Finset.mem_filter,mem_contourBelow]
  constructor
  · rintro ⟨⟨_,hx⟩,hp,h5⟩; exact ⟨hp,h5,hx⟩
  · rintro ⟨hp,h5,hx⟩; exact ⟨⟨hp.pos,hx⟩,hp,h5⟩

theorem contourPrimorial_squarefree (x : ℝ) : Squarefree (contourPrimorial x) := by
  have h : PrimeSupport (contourPrimeSupport x).toList := by
    refine ⟨Finset.nodup_toList _,?_⟩
    intro p hp
    exact (mem_contourPrimeSupport.mp (Finset.mem_toList.mp hp)).1
  simpa only [contourPrimorial,Finset.prod_toList] using h.squarefree

theorem contourPrimorial_coprime_six (x : ℝ) : (contourPrimorial x).Coprime 6 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have h := mem_contourPrimeSupport.mp hp
  exact prime_coprime_six_of_ge_five h.1 h.2.1

/-- Under the strict cutoff, squarefreeness and the wheel restriction are
precisely divisibility by the paper's prime product. -/
theorem contourPrimorial_dvd_iff {n : ℕ} {x : ℝ} (hn : n∈contourBelow x) :
    n∣contourPrimorial x ↔ n.Coprime 6 ∧ Squarefree n := by
  constructor
  · intro hd
    exact ⟨Nat.Coprime.of_dvd_left hd (contourPrimorial_coprime_six x),
      (contourPrimorial_squarefree x).squarefree_of_dvd hd⟩
  · rintro ⟨hc,hs⟩
    have hsub : n.primeFactors ⊆ contourPrimeSupport x := by
      intro p hp
      obtain ⟨hpp,hpn⟩ := (Nat.mem_primeFactors_of_ne_zero hs.ne_zero).mp hp
      have h5 := prime_ge_five_of_coprime_six hpp (Nat.Coprime.of_dvd_left hpn hc)
      have hle := Nat.le_of_dvd (mem_contourBelow.mp hn).1 hpn
      exact mem_contourPrimeSupport.mpr ⟨hpp,h5,
        lt_of_le_of_lt (by exact_mod_cast hle) (mem_contourBelow.mp hn).2⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub

theorem contourSquarefreeSum_eq_divisorSum (A : ℕ→ℝ) (x : ℝ) :
    contourSum (restrictSix (contourSquarefreeWeight A)) x=
      ∑ n∈(contourBelow x).filter (fun n => n∣contourPrimorial x),∏ p∈n.primeFactors,A p := by
  rw [contourSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [contourPrimorial_dvd_iff hn,restrictSix_apply,contourSquarefreeWeight_apply]
  split_ifs <;> simp_all

/-- This identifies Q6 with the manuscript's sum over divisors of P_[5,x). -/
theorem Q6_eq_prime_support_sum (x : ℝ) :
    Q6 x=∑ n∈(contourBelow x).filter (fun n => n∣contourPrimorial x),
      ∏ p∈n.primeFactors,2*((p:ℝ)+1)/((p:ℝ)-2) :=
  contourSquarefreeSum_eq_divisorSum qContourPrimeWeight x

theorem G2_eq_prime_support_sum (x : ℝ) :
    G2 x=∑ n∈(contourBelow x).filter (fun n => n∣contourPrimorial x),
      ∏ p∈n.primeFactors,2/((p:ℝ)-2) :=
  contourSquarefreeSum_eq_divisorSum gContourPrimeWeight x

theorem D6_eq_sum (x : ℝ) :
    D6 x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),(n.divisors.card:ℝ) := by
  simp only [D6,contourSum,d6Arithmetic_apply,Finset.sum_filter]

theorem T6_eq_sum (x : ℝ) :
    T6 x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),(n.divisors.card:ℝ)/(n:ℝ) := by
  simp only [T6,contourSum,t6Arithmetic_apply,Finset.sum_filter]

theorem Q6_convolution_coprime (x : ℝ) :
    Q6 x=∑ d∈(contourBelow x).filter (fun d => d.Coprime 6),
      qContourCorrection d*D6 (x/(d:ℝ)) := by
  rw [Q6_convolution,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.Coprime 6
  · rw [if_pos hd]
  · rw [if_neg hd,qContourCorrection_eq_zero hd,zero_mul]

theorem G2_convolution_coprime (x : ℝ) :
    G2 x=∑ d∈(contourBelow x).filter (fun d => d.Coprime 6),
      gContourCorrection d*T6 (x/(d:ℝ)) := by
  rw [G2_convolution,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.Coprime 6
  · rw [if_pos hd]
  · rw [if_neg hd,gContourCorrection_eq_zero hd,zero_mul]

end
end TwinJacobsthal
