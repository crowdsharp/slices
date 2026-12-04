import Goldbach.J0Arithmetic
import Goldbach.QArithmeticBridge
import TwinJacobsthal.ContourPrimeSupport

/-! The inclusive J0 sum, its exact arithmetic meaning, and comparison with
finite prime supports. Endpoint transfer to the companion G2 follows separately. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def J0Inclusive (W : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, TwinJacobsthal.gContourArithmetic n

theorem gPrimeWeight_nonneg {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ TwinJacobsthal.gContourPrimeWeight p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold TwinJacobsthal.gContourPrimeWeight
  exact div_nonneg (by positivity) (by linarith)

theorem gArithmetic_nonneg (n : ℕ) : 0 ≤ TwinJacobsthal.gContourArithmetic n := by
  rw [TwinJacobsthal.gContourArithmetic_apply]
  split_ifs with hn
  · apply Finset.prod_nonneg
    intro p hp
    exact gPrimeWeight_nonneg (TwinJacobsthal.prime_ge_five_of_coprime_six
      (Nat.prime_of_mem_primeFactors hp)
      (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hn.1))
  · exact le_rfl

theorem gArithmetic_eq_of_dvd {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {n : ℕ} (hn : n ∣ primeProduct P) :
    TwinJacobsthal.gContourArithmetic n =
      ∏ p ∈ n.primeFactors, 2/((p : ℝ)-2) := by
  rw [TwinJacobsthal.gContourArithmetic_apply, if_pos]
  exact ⟨Nat.Coprime.of_dvd_left hn (primeProduct_coprime_six hP),
    (primeProduct_squarefree (fun p hp => (hP p hp).1)).squarefree_of_dvd hn⟩

theorem J_eq_filtered_arithmetic {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    J P W = ∑ n ∈ (primeProduct P).divisors.filter (fun n : ℕ => (n : ℝ) ≤ W),
      TwinJacobsthal.gContourArithmetic n := by
  rw [J, divisorSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [gArithmetic_eq_of_dvd hP (Nat.mem_divisors.mp hn).1]

theorem J0Inclusive_nonneg (W : ℝ) : 0 ≤ J0Inclusive W :=
  Finset.sum_nonneg (fun n _ => gArithmetic_nonneg n)

theorem J_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    0 ≤ J P W := by
  rw [J_eq_filtered_arithmetic hP]
  exact Finset.sum_nonneg (fun n _ => gArithmetic_nonneg n)

theorem J_le_J0Inclusive {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 0 ≤ W) : J P W ≤ J0Inclusive W := by
  rw [J_eq_filtered_arithmetic hP]
  unfold J0Inclusive
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.le_floor_iff hW).mpr hnW⟩
  · intro n _ _
    exact gArithmetic_nonneg n

/-- Every term at the inclusive endpoint lies below any larger strict cutoff. -/
theorem J0Inclusive_le_strict {W x : ℝ} (hW : 0 ≤ W) (hWx : W < x) :
    J0Inclusive W ≤ TwinJacobsthal.G2 x := by
  unfold J0Inclusive TwinJacobsthal.G2 TwinJacobsthal.contourSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    exact TwinJacobsthal.mem_contourBelow.mpr
      ⟨hn, ((Nat.le_floor_iff hW).mp hnW).trans_lt hWx⟩
  · intro n _ _
    exact gArithmetic_nonneg n

theorem one_le_J {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : 1 ≤ J P W := by
  rw [J_eq_filtered_arithmetic hP]
  have h1 : 1 ∈ (primeProduct P).divisors.filter (fun n : ℕ => (n : ℝ) ≤ W) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨one_dvd _, ne_of_gt (primeProduct_pos (fun p hp => (hP p hp).1))⟩, by simpa using hW⟩
  have h := Finset.single_le_sum (fun n _ => gArithmetic_nonneg n) h1
  simpa [TwinJacobsthal.gContourArithmetic_apply] using h

theorem J0Inclusive_eq_one {W : ℝ} (hW : 1 ≤ W) (h5 : W < 5) :
    J0Inclusive W = 1 := by
  unfold J0Inclusive
  have hW0 : 0 ≤ W := by linarith
  rw [Finset.sum_eq_single 1]
  · norm_num [TwinJacobsthal.gContourArithmetic_apply]
  · intro n hn hn1
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    have hn5 : n < 5 := by
      exact_mod_cast (((Nat.le_floor_iff hW0).mp hnW).trans_lt h5)
    have hn2 : 2 ≤ n := by omega
    have hnc : ¬n.Coprime 6 := by interval_cases n <;> decide
    simp [TwinJacobsthal.gContourArithmetic_apply, hnc]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨le_refl 1, (Nat.le_floor_iff hW0).mpr (by simpa using hW)⟩)).elim

theorem J_eq_one_of_lt_five {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) (h5 : W < 5) : J P W = 1 := by
  apply le_antisymm _ (one_le_J hP hW)
  exact (J_le_J0Inclusive hP (by linarith)).trans_eq (J0Inclusive_eq_one hW h5)

/-- Once all eligible primes below the level are present, the finite support
has exactly the global inclusive sum. -/
theorem J_eq_J0Inclusive_of_cover {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ P) :
    J P W = J0Inclusive W := by
  rw [J_eq_filtered_arithmetic hP]
  unfold J0Inclusive
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hn, hnW⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.le_floor_iff hW).mpr hnW⟩
  · intro n hn hnot
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    have hnW' := (Nat.le_floor_iff hW).mp hnW
    rw [TwinJacobsthal.gContourArithmetic_apply]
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

theorem J0Inclusive_eq_roughPrimes {W : ℝ} (hW : 0 ≤ W) :
    J0Inclusive W = J (roughPrimes (⌊W⌋₊+1)) W := by
  symm
  apply J_eq_J0Inclusive_of_cover
    (fun p hp => ⟨(mem_roughPrimes.mp hp).2.2, (mem_roughPrimes.mp hp).2.1⟩) hW
  intro p hp h5 hpW
  exact mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hW).mpr hpW), h5, hp⟩

/-- Exact agreement with the rational regression definition at every real level. -/
theorem J0Inclusive_eq_jFinite (W : ℝ) :
    J0Inclusive W = (PaperAudit.jFinite ⌊W⌋₊ : ℝ) := by
  unfold J0Inclusive PaperAudit.jFinite
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  rw [TwinJacobsthal.gContourArithmetic_apply]
  by_cases hc : n.Coprime 6 ∧ Squarefree n
  · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩]
    push_cast
    rfl
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.2, h.1⟩)]
    norm_num

/-- In particular the exact rational checks and the analytic sum use the same J0. -/
theorem J0Inclusive_nat (N : ℕ) :
    J0Inclusive N = (PaperAudit.jFinite N : ℝ) := by
  simpa using J0Inclusive_eq_jFinite (N : ℝ)

/-- The inclusive sum is increasing because every eligible arithmetic weight is nonnegative. -/
theorem J0Inclusive_monotone : Monotone J0Inclusive := by
  intro x y hxy
  unfold J0Inclusive
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  · intro n _ _
    exact gArithmetic_nonneg n

end ArithmeticSupports
end Goldbach
