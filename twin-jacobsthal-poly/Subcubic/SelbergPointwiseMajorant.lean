import Subcubic.SelbergWeightMass

/-! The nonnegative convolution majorant in Lemma 4.6, including the
non-squarefree inputs where the convolution need not vanish. -/
namespace Subcubic
open scoped BigOperators

noncomputable def selbergPsi (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then ∏ p ∈ n.primeFactors, (2:ℝ)/(p-1:ℕ) else 0

noncomputable def oddSquarefreeIndicator (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then 1 else 0

noncomputable def selbergUpsilonTerm (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then
    ∏ p ∈ n.primeFactors, ((p:ℝ)+1)/(p-1:ℕ) else 0

noncomputable def selbergConvolution (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, selbergPsi d * oddSquarefreeIndicator (n/d)

theorem selbergPsi_nonneg (n : ℕ) : 0 ≤ selbergPsi n := by
  unfold selbergPsi
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => by positivity)
  · rfl

theorem oddSquarefreeIndicator_nonneg (n : ℕ) : 0 ≤ oddSquarefreeIndicator n := by
  unfold oddSquarefreeIndicator
  split_ifs <;> norm_num

theorem selbergConvolution_nonneg (n : ℕ) : 0 ≤ selbergConvolution n :=
  Finset.sum_nonneg (fun d _ => mul_nonneg (selbergPsi_nonneg d)
    (oddSquarefreeIndicator_nonneg (n/d)))

theorem squarefree_product_divisor_sum (c : ℕ → ℝ) {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, c p) =
      ∏ p ∈ n.primeFactors, (1+c p) := by
  have h := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors c).prodPrimeFactors_one_add_of_squarefree hn
  calc
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, c p) =
        ∑ d ∈ n.divisors, ArithmeticFunction.prodPrimeFactors c d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne').symm
    _ = ∏ p ∈ n.primeFactors, (1+ArithmeticFunction.prodPrimeFactors c p) := h.symm
    _ = ∏ p ∈ n.primeFactors, (1+c p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      rw [ArithmeticFunction.prodPrimeFactors_apply hprime.ne_zero, hprime.primeFactors]
      simp

theorem selbergConvolution_eq_of_odd_squarefree {n : ℕ}
    (ho : Odd n) (hs : Squarefree n) :
    selbergConvolution n = ∏ p ∈ n.primeFactors, ((p:ℝ)+1)/(p-1:ℕ) := by
  have he : selbergConvolution n = ∑ d ∈ n.divisors,
      ∏ p ∈ d.primeFactors, (2:ℝ)/(p-1:ℕ) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdN := Nat.dvd_of_mem_divisors hd
    have hrN : n/d ∣ n := Nat.div_dvd_of_dvd hdN
    have hdgood : Odd d ∧ Squarefree d := ⟨ho.of_dvd_nat hdN, hs.squarefree_of_dvd hdN⟩
    have hrgood : Odd (n/d) ∧ Squarefree (n/d) := ⟨ho.of_dvd_nat hrN, hs.squarefree_of_dvd hrN⟩
    simp only [selbergPsi, oddSquarefreeIndicator, if_pos hdgood, if_pos hrgood, mul_one]
  rw [he, squarefree_product_divisor_sum _ hs]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hd : (p-1:ℕ) ≠ 0 := by omega
  have hcast : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
  rw [hcast]
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
  field_simp [ne_of_gt (by linarith : (0:ℝ) < p-1)]
  <;> ring

theorem selbergUpsilonTerm_le_convolution (n : ℕ) :
    selbergUpsilonTerm n ≤ selbergConvolution n := by
  by_cases hn : Odd n ∧ Squarefree n
  · rw [selbergUpsilonTerm, if_pos hn, selbergConvolution_eq_of_odd_squarefree hn.1 hn.2]
  · rw [selbergUpsilonTerm, if_neg hn]
    exact selbergConvolution_nonneg n

theorem oddSelbergUpsilon_eq_sum_terms (W : ℝ) :
    oddSelbergUpsilon W = ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, selbergUpsilonTerm n := by
  simp only [oddSelbergUpsilon, oddRadicals, Finset.sum_filter, selbergUpsilonTerm]

theorem oddSelbergUpsilon_le_convolution_sum (W : ℝ) :
    oddSelbergUpsilon W ≤ ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, selbergConvolution n := by
  rw [oddSelbergUpsilon_eq_sum_terms]
  exact Finset.sum_le_sum (fun n _ => selbergUpsilonTerm_le_convolution n)

end Subcubic
