import BrunTitchmarsh.SelbergOptimization

/-! The squarefree sieve support and the exact L1 identity for divisor-sum weights.
The equality between these weights' divisor transform and the optimal diagonal
coordinates is proved separately in `OptimalWeights.lean`.
-/
namespace BrunTitchmarsh
open Finset

noncomputable def sieveSupport (M W : ℕ) : Finset ℕ := by
  classical
  exact (range (W + 1)).filter (fun n => Squarefree n ∧ n.Coprime M)

theorem mem_sieveSupport {M W n : ℕ} :
    n ∈ sieveSupport M W ↔ n ≤ W ∧ Squarefree n ∧ n.Coprime M := by
  classical
  simp [sieveSupport, Nat.lt_succ_iff]

theorem sieveSupport_one {M W : ℕ} (hW : 1 ≤ W) : 1 ∈ sieveSupport M W := by
  rw [mem_sieveSupport]
  exact ⟨hW, squarefree_one, Nat.coprime_one_left M⟩

theorem sieveSupport_nonzero {M W n : ℕ} (hn : n ∈ sieveSupport M W) : n ≠ 0 :=
  (mem_sieveSupport.mp hn).2.1.ne_zero

theorem sieveSupport_divisorClosed (M W : ℕ) : DivisorClosed (sieveSupport M W) := by
  intro n hn d hd
  obtain ⟨hnW, hsq, hc⟩ := mem_sieveSupport.mp hn
  have hdvd := (Nat.mem_divisors.mp hd).1
  rw [mem_sieveSupport]
  exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd).trans hnW,
    hsq.squarefree_of_dvd hdvd, hc.of_dvd_left hdvd⟩

theorem selbergJ_eq_reciprocal_totient {D : Finset ℕ} (hsq : ∀ n ∈ D, Squarefree n) :
    selbergJ D = ∑ n ∈ D, (1 : ℝ) / n.totient := by
  apply sum_congr rfl
  intro n hn
  have h : (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq n hn)
  rw [h]

noncomputable def sieveUpsilon (D : Finset ℕ) : ℝ :=
  ∑ n ∈ D, ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1)

theorem squarefree_divisor_sum_over_totient {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, (d : ℝ)) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have hs : (∏ p ∈ n.primeFactors, (1 + p)) = ∑ d ∈ n.divisors, d := by
    simpa only [ArithmeticFunction.id_apply] using
      ArithmeticFunction.isMultiplicative_id.prodPrimeFactors_one_add_of_squarefree hn
  have ht : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]
  have hs' : (∑ d ∈ n.divisors, (d : ℝ)) = ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) := by
    have hnat : (∑ d ∈ n.divisors, d) = ∏ p ∈ n.primeFactors, (p + 1) := by
      simpa only [Nat.add_comm 1] using hs.symm
    have hreal := congrArg (fun k : ℕ => (k : ℝ)) hnat
    simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hreal
  rw [hs', ht, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  norm_num

noncomputable def selbergWeight (D : Finset ℕ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / selbergJ D *
    ∑ n ∈ D, if d ∣ n then (1 : ℝ) / n.totient else 0

theorem selbergWeight_one {D : Finset ℕ} (h1 : 1 ∈ D)
    (hsq : ∀ n ∈ D, Squarefree n) : selbergWeight D 1 = 1 := by
  have hJ := (selbergJ_pos h1).ne'
  simp only [selbergWeight, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    Nat.cast_one, mul_one, one_dvd, if_true]
  rw [← selbergJ_eq_reciprocal_totient hsq]
  exact one_div_mul_cancel hJ

theorem abs_selbergWeight {D : Finset ℕ} (h1 : 1 ∈ D)
    {d : ℕ} (hsq : Squarefree d) :
    |selbergWeight D d| = (d : ℝ) / selbergJ D *
      ∑ n ∈ D, if d ∣ n then (1 : ℝ) / n.totient else 0 := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
  have hs : 0 ≤ ∑ n ∈ D, if d ∣ n then (1 : ℝ) / n.totient else 0 := by
    apply sum_nonneg
    intro n _
    split_ifs <;> positivity
  simp only [selbergWeight, abs_mul, abs_div, hμ, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
    abs_of_pos (selbergJ_pos h1), abs_of_nonneg hs, one_mul]

/-- Exact DIT L1 identity, with no bound on the weights substituted for it. -/
theorem selbergWeight_L1 {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ n ∈ D, Squarefree n) :
    weightL1 D (selbergWeight D) = sieveUpsilon D / selbergJ D := by
  unfold weightL1
  have habs : (∑ d ∈ D, |selbergWeight D d|) =
      ∑ d ∈ D, (d : ℝ) / selbergJ D *
        ∑ n ∈ D, if d ∣ n then (1 : ℝ) / n.totient else 0 :=
    sum_congr rfl (fun d hd => abs_selbergWeight h1 (hsq d hd))
  rw [habs]
  simp only [mul_sum]
  rw [sum_comm]
  unfold sieveUpsilon
  rw [sum_div]
  apply sum_congr rfl
  intro n hn
  calc
    _ = (∑ d ∈ D, if d ∣ n then (d : ℝ) else 0) / (n.totient : ℝ) / selbergJ D := by
      rw [sum_div, sum_div]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp
      all_goals ring
    _ = _ := by
      rw [sum_dvd_eq_divisor_sum hD hn (hsq n hn).ne_zero,
        squarefree_divisor_sum_over_totient (hsq n hn)]

end BrunTitchmarsh
