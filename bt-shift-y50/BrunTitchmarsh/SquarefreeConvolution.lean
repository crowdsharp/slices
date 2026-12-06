import BrunTitchmarsh.SieveWeights

/-! Exact arithmetic-function form of the manuscript's squarefree convolution.
All products of arithmetic functions below denote Dirichlet convolution;
`pmul` explicitly denotes pointwise multiplication.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

noncomputable def coprimeRestriction (M : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime M then f n else 0, by simp⟩

theorem coprimeRestriction_apply (M n : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeRestriction M f n = if n.Coprime M then f n else 0 := rfl

theorem coprimeRestriction_multiplicative (M : ℕ) {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (coprimeRestriction M f).IsMultiplicative := by
  refine ⟨by simp [coprimeRestriction_apply, hf.map_one], ?_⟩
  intro m n hmn
  simp only [coprimeRestriction_apply, Nat.coprime_mul_iff_left,
    hf.map_mul_of_coprime hmn]
  split_ifs <;> simp_all

noncomputable def squarefreeKernel (M : ℕ) : ArithmeticFunction ℝ :=
  coprimeRestriction M ((moebius : ArithmeticFunction ℝ).pmul moebius)

theorem squarefreeKernel_multiplicative (M : ℕ) :
    (squarefreeKernel M).IsMultiplicative :=
  coprimeRestriction_multiplicative M
    (isMultiplicative_moebius.intCast.pmul isMultiplicative_moebius.intCast)

theorem squarefreeKernel_apply (M n : ℕ) :
    squarefreeKernel M n = if Squarefree n ∧ n.Coprime M then 1 else 0 := by
  classical
  rw [squarefreeKernel, coprimeRestriction_apply, pmul_apply, ← pow_two]
  have hμ : (moebius n : ℝ) ^ 2 = if Squarefree n then 1 else 0 := by
    exact_mod_cast (moebius_sq (n := n))
  change (if n.Coprime M then (moebius n : ℝ) ^ 2 else 0) = _
  rw [hμ]
  split_ifs <;> simp_all

noncomputable def upsilonKernel (M : ℕ) : ArithmeticFunction ℝ :=
  (squarefreeKernel M).pmul (prodPrimeFactors (fun p => ((p : ℝ) + 1) / (p - 1)))

theorem upsilonKernel_multiplicative (M : ℕ) :
    (upsilonKernel M).IsMultiplicative :=
  (squarefreeKernel_multiplicative M).pmul (IsMultiplicative.prodPrimeFactors _)

noncomputable def liouvilleSign : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (-1 : ℝ) ^ cardFactors n, by simp⟩

theorem liouvilleSign_apply {n : ℕ} (hn : n ≠ 0) :
    liouvilleSign n = (-1 : ℝ) ^ cardFactors n := by simp [liouvilleSign, hn]

theorem liouvilleSign_multiplicative : liouvilleSign.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [liouvilleSign], ?_⟩
  intro m n hm hn _
  rw [liouvilleSign_apply (mul_ne_zero hm hn), liouvilleSign_apply hm,
    liouvilleSign_apply hn, cardFactors_mul hm hn, pow_add]

/-- The manuscript's v₁: alternating on each prime-power tower. -/
noncomputable def convolutionWeight (M : ℕ) : ArithmeticFunction ℝ :=
  coprimeRestriction M (liouvilleSign.pmul
    (prodPrimeFactors (fun p => (-2 : ℝ) / ((p : ℝ) - 1))))

theorem convolutionWeight_multiplicative (M : ℕ) :
    (convolutionWeight M).IsMultiplicative :=
  coprimeRestriction_multiplicative M
    (liouvilleSign_multiplicative.pmul (IsMultiplicative.prodPrimeFactors _))

theorem convolutionWeight_one (M : ℕ) : convolutionWeight M 1 = 1 :=
  (convolutionWeight_multiplicative M).map_one

theorem convolutionWeight_eq_zero {M n : ℕ} (hn : ¬n.Coprime M) :
    convolutionWeight M n = 0 := by simp [convolutionWeight, coprimeRestriction_apply, hn]

theorem convolutionWeight_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    convolutionWeight M (p ^ (k + 1)) =
      if p.Coprime M then (-1 : ℝ) ^ k * (2 / ((p : ℝ) - 1)) else 0 := by
  rw [convolutionWeight, coprimeRestriction_apply]
  simp only [Nat.coprime_pow_left_iff (Nat.succ_pos k)]
  split_ifs
  · rw [pmul_apply, liouvilleSign_apply (pow_ne_zero _ hp.ne_zero),
      cardFactors_apply_prime_pow hp, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero)]
    rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, prod_singleton, pow_succ]
    ring
  · rfl


theorem squarefreeKernel_one (M : ℕ) : squarefreeKernel M 1 = 1 :=
  (squarefreeKernel_multiplicative M).map_one

theorem squarefreeKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    squarefreeKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then 1 else 0 := by
  simp only [squarefreeKernel_apply, Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero k),
    Nat.coprime_pow_left_iff (Nat.succ_pos k)]
  simp [hp.squarefree]

theorem upsilonKernel_apply (M n : ℕ) :
    upsilonKernel M n = if Squarefree n ∧ n.Coprime M then
      ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1) else 0 := by
  classical
  rw [upsilonKernel, pmul_apply, squarefreeKernel_apply]
  split_ifs with h
  · rw [one_mul, prodPrimeFactors_apply h.1.ne_zero]
  · rw [zero_mul]

theorem upsilonKernel_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    upsilonKernel M (p ^ (k + 1)) =
      if k = 0 ∧ p.Coprime M then ((p : ℝ) + 1) / ((p : ℝ) - 1) else 0 := by
  simp only [upsilonKernel_apply, Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero k),
    Nat.coprime_pow_left_iff (Nat.succ_pos k),
    Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, prod_singleton]
  simp [hp.squarefree]

/-- Only divisors 1 and p survive convolution with the squarefree kernel at p^(k+1). -/
theorem squarefreeKernel_convolve_prime_pow (M : ℕ) (g : ArithmeticFunction ℝ)
    {p k : ℕ} (hp : p.Prime) :
    (squarefreeKernel M * g) (p ^ (k + 1)) =
      g (p ^ (k + 1)) + (if p.Coprime M then 1 else 0) * g (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => squarefreeKernel M a * g b),
    Nat.sum_divisors_prime_pow hp]
  rw [sum_eq_add 0 1 (by decide)]
  · simp only [pow_zero, squarefreeKernel_one, Nat.div_one, one_mul, pow_one]
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      simpa using Nat.pow_div (show 1 ≤ k + 1 by omega) hp.pos
    rw [hdiv]
    have hsf : squarefreeKernel M p = if p.Coprime M then 1 else 0 := by
      simpa using squarefreeKernel_prime_pow M (k := 0) hp
    rw [hsf]
  · intro j _ hj
    have hsf : squarefreeKernel M (p ^ j) = 0 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1
      rw [squarefreeKernel_prime_pow M hp, if_neg]
      intro h
      exact hj.2 (by omega)
    rw [hsf, zero_mul]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

/-- Pointwise squarefree convolution, proved by multiplicativity and prime powers. -/
theorem squarefree_convolution (M : ℕ) :
    squarefreeKernel M * convolutionWeight M = upsilonKernel M := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((squarefreeKernel_multiplicative M).mul (convolutionWeight_multiplicative M))
    _ (upsilonKernel_multiplicative M)).mpr
  intro p k hp
  cases k with
  | zero => simp [mul_apply_one, squarefreeKernel_one, convolutionWeight_one,
      (upsilonKernel_multiplicative M).map_one]
  | succ k =>
    rw [squarefreeKernel_convolve_prime_pow M _ hp,
      convolutionWeight_prime_pow M hp, upsilonKernel_prime_pow M hp]
    by_cases hc : p.Coprime M
    · cases k with
      | zero =>
        simp only [hc, and_self, if_true, pow_zero, one_mul, convolutionWeight_one]
        have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
        split_ifs <;> simp_all
        field_simp
        ring
      | succ k =>
        rw [convolutionWeight_prime_pow M hp]
        simp only [hc, Nat.succ_ne_zero, false_and, if_false, if_true, one_mul, pow_succ]
        split_ifs
        simp_all
    · split_ifs <;> simp_all

end BrunTitchmarsh
