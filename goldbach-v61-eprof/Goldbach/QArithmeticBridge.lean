import Goldbach.ArithmeticCertificates
import TwinJacobsthal.ContourPrimeSupport

/-! Transfer from finite Goldbach prime supports to the companion's Q6.
The inclusive cutoff is kept explicit; it is not identified with a strict sum. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def Q6Inclusive (W : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, TwinJacobsthal.qContourArithmetic n

theorem qPrimeWeight_nonneg {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ TwinJacobsthal.qContourPrimeWeight p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold TwinJacobsthal.qContourPrimeWeight
  exact div_nonneg (by positivity) (by linarith)

theorem qArithmetic_nonneg (n : ℕ) : 0 ≤ TwinJacobsthal.qContourArithmetic n := by
  rw [TwinJacobsthal.qContourArithmetic_apply]
  split_ifs with hn
  · apply Finset.prod_nonneg
    intro p hp
    exact qPrimeWeight_nonneg (TwinJacobsthal.prime_ge_five_of_coprime_six
      (Nat.prime_of_mem_primeFactors hp)
      (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hn.1))
  · exact le_rfl

theorem primeProduct_coprime_six {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) : (primeProduct P).Coprime 6 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact TwinJacobsthal.prime_coprime_six_of_ge_five (hP p hp).1 (hP p hp).2

theorem qArithmetic_eq_of_dvd {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {n : ℕ} (hn : n ∣ primeProduct P) :
    TwinJacobsthal.qContourArithmetic n =
      ∏ p ∈ n.primeFactors, 2*((p : ℝ)+1)/((p : ℝ)-2) := by
  rw [TwinJacobsthal.qContourArithmetic_apply, if_pos]
  exact ⟨Nat.Coprime.of_dvd_left hn (primeProduct_coprime_six hP),
    (primeProduct_squarefree (fun p hp => (hP p hp).1)).squarefree_of_dvd hn⟩

theorem Q_eq_filtered_arithmetic {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    Q P W = ∑ n ∈ (primeProduct P).divisors.filter (fun n : ℕ => (n : ℝ) ≤ W),
      TwinJacobsthal.qContourArithmetic n := by
  rw [Q, divisorSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [qArithmetic_eq_of_dvd hP (Nat.mem_divisors.mp hn).1]

theorem Q6Inclusive_nonneg (W : ℝ) : 0 ≤ Q6Inclusive W :=
  Finset.sum_nonneg (fun n _ => qArithmetic_nonneg n)

theorem Q_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    0 ≤ Q P W := by
  rw [Q_eq_filtered_arithmetic hP]
  exact Finset.sum_nonneg (fun n _ => qArithmetic_nonneg n)

theorem Q_le_Q6Inclusive {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 0 ≤ W) : Q P W ≤ Q6Inclusive W := by
  rw [Q_eq_filtered_arithmetic hP]
  unfold Q6Inclusive
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.le_floor_iff hW).mpr hnW⟩
  · intro n _ _
    exact qArithmetic_nonneg n

/-- Every term at the inclusive endpoint lies below any larger strict cutoff. -/
theorem Q6Inclusive_le_strict {W x : ℝ} (hW : 0 ≤ W) (hWx : W < x) :
    Q6Inclusive W ≤ TwinJacobsthal.Q6 x := by
  unfold Q6Inclusive TwinJacobsthal.Q6 TwinJacobsthal.contourSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    exact TwinJacobsthal.mem_contourBelow.mpr
      ⟨hn, ((Nat.le_floor_iff hW).mp hnW).trans_lt hWx⟩
  · intro n _ _
    exact qArithmetic_nonneg n

theorem one_le_Q {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : 1 ≤ Q P W := by
  rw [Q_eq_filtered_arithmetic hP]
  have h1 : 1 ∈ (primeProduct P).divisors.filter (fun n : ℕ => (n : ℝ) ≤ W) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨one_dvd _, ne_of_gt (primeProduct_pos (fun p hp => (hP p hp).1))⟩, by simpa using hW⟩
  have h := Finset.single_le_sum (fun n _ => qArithmetic_nonneg n) h1
  simpa [TwinJacobsthal.qContourArithmetic_apply] using h

theorem Q6Inclusive_eq_one {W : ℝ} (hW : 1 ≤ W) (h5 : W < 5) :
    Q6Inclusive W = 1 := by
  unfold Q6Inclusive
  have hW0 : 0 ≤ W := by linarith
  rw [Finset.sum_eq_single 1]
  · norm_num [TwinJacobsthal.qContourArithmetic_apply]
  · intro n hn hn1
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    have hn5 : n < 5 := by
      exact_mod_cast (((Nat.le_floor_iff hW0).mp hnW).trans_lt h5)
    have hn2 : 2 ≤ n := by omega
    have hnc : ¬n.Coprime 6 := by interval_cases n <;> decide
    simp [TwinJacobsthal.qContourArithmetic_apply, hnc]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨le_refl 1, (Nat.le_floor_iff hW0).mpr (by simpa using hW)⟩)).elim

theorem Q_eq_one_of_lt_five {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) (h5 : W < 5) : Q P W = 1 := by
  apply le_antisymm _ (one_le_Q hP hW)
  exact (Q_le_Q6Inclusive hP (by linarith)).trans_eq (Q6Inclusive_eq_one hW h5)

/-- Once all eligible primes below the level are present, the finite support
has exactly the global inclusive sum. -/
theorem Q_eq_Q6Inclusive_of_cover {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    Q P W = Q6Inclusive W := by
  rw [Q_eq_filtered_arithmetic hP]
  unfold Q6Inclusive
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.le_floor_iff hW).mpr hnW⟩
  · intro n hn hnot
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    have hnW' := (Nat.le_floor_iff hW).mp hnW
    rw [TwinJacobsthal.qContourArithmetic_apply]
    split_ifs with hc
    · exfalso
      apply hnot
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,
        ne_of_gt (primeProduct_pos (fun p hp => (hP p hp).1))⟩, hnW'⟩
      apply (dvd_primeProduct_iff (fun p hp => (hP p hp).1) n).mpr
      refine ⟨hc.2, ?_⟩
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      exact hcover p hpp (TwinJacobsthal.prime_ge_five_of_coprime_six hpp
        (Nat.Coprime.of_dvd_left hpn hc.1))
        ((by exact_mod_cast Nat.le_of_dvd hn hpn : (p : ℝ) ≤ n).trans hnW')
    · rfl

theorem Q6Inclusive_eq_roughPrimes {W : ℝ} (hW : 0 ≤ W) :
    Q6Inclusive W = Q (roughPrimes (⌊W⌋₊+1)) W := by
  symm
  apply Q_eq_Q6Inclusive_of_cover
    (fun p hp => ⟨(mem_roughPrimes.mp hp).2.2, (mem_roughPrimes.mp hp).2.1⟩) hW
  intro p hp h5 hpW
  exact mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hW).mpr hpW), h5, hp⟩

end ArithmeticSupports
end Goldbach
