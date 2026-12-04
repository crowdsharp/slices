import Subcubic.SelbergPointwiseMajorant

/-! The paper's nonnegative multiplicative function and its two weighted
arithmetic functions, prepared for Euler-product estimates. -/
namespace Subcubic

theorem selbergPsi_zero : selbergPsi 0 = 0 := by norm_num [selbergPsi]

theorem selbergPsi_one : selbergPsi 1 = 1 := by norm_num [selbergPsi]

theorem selbergPsi_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    selbergPsi p = (2:ℝ)/(p-1:ℕ) := by
  simp [selbergPsi, ho, hp.squarefree, hp.primeFactors]

theorem selbergPsi_mul {m n : ℕ} (hc : m.Coprime n) :
    selbergPsi (m*n) = selbergPsi m * selbergPsi n := by
  by_cases hm : Odd m ∧ Squarefree m
  · by_cases hn : Odd n ∧ Squarefree n
    · have hmn : Odd (m*n) ∧ Squarefree (m*n) :=
        ⟨hm.1.mul hn.1, (Nat.squarefree_mul hc).mpr ⟨hm.2,hn.2⟩⟩
      simp only [selbergPsi, if_pos hm, if_pos hn, if_pos hmn,
        Nat.primeFactors_mul hm.2.ne_zero hn.2.ne_zero,
        Finset.prod_union hc.disjoint_primeFactors]
    · have hmn : ¬ (Odd (m*n) ∧ Squarefree (m*n)) := fun h =>
        hn ⟨h.1.of_dvd_nat (dvd_mul_left n m),h.2.of_mul_right⟩
      simp only [selbergPsi, if_neg hn, if_neg hmn, mul_zero]
  · have hmn : ¬ (Odd (m*n) ∧ Squarefree (m*n)) := fun h =>
      hm ⟨h.1.of_dvd_nat (dvd_mul_right m n),h.2.of_mul_left⟩
    simp only [selbergPsi, if_neg hm, if_neg hmn, zero_mul]

noncomputable def selbergPsiArithmetic : ArithmeticFunction ℝ where
  toFun := selbergPsi
  map_zero' := selbergPsi_zero

noncomputable def selbergFirstMomentArithmetic : ArithmeticFunction ℝ where
  toFun n := selbergPsi n/(n:ℝ)
  map_zero' := by simp

noncomputable def selbergSqrtMomentArithmetic : ArithmeticFunction ℝ where
  toFun n := selbergPsi n/Real.sqrt (n:ℝ)
  map_zero' := by simp

theorem selbergPsi_isMultiplicative : selbergPsiArithmetic.IsMultiplicative :=
  ⟨selbergPsi_one,fun h => selbergPsi_mul h⟩

theorem selbergFirstMoment_isMultiplicative : selbergFirstMomentArithmetic.IsMultiplicative := by
  constructor
  · simp [selbergFirstMomentArithmetic, selbergPsi_one]
  · intro m n hc
    change selbergPsi (m*n)/((m*n:ℕ):ℝ) = (selbergPsi m/(m:ℝ))*(selbergPsi n/(n:ℝ))
    rw [selbergPsi_mul hc, Nat.cast_mul, mul_div_mul_comm]

theorem selbergSqrtMoment_isMultiplicative : selbergSqrtMomentArithmetic.IsMultiplicative := by
  constructor
  · simp [selbergSqrtMomentArithmetic, selbergPsi_one]
  · intro m n hc
    change selbergPsi (m*n)/Real.sqrt ((m*n:ℕ):ℝ) =
      (selbergPsi m/Real.sqrt (m:ℝ))*(selbergPsi n/Real.sqrt (n:ℝ))
    rw [selbergPsi_mul hc, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_div_mul_comm]

end Subcubic
