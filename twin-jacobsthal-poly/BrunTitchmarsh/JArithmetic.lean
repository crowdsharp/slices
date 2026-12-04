import BrunTitchmarsh.JConvolution
import BrunTitchmarsh.UpsilonDensity

/-! The weighted count and harmonic sum are attached to the existing Selberg J. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem prod_prime_ratio_eq_div_totient {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1)) = (n : ℝ) / n.totient := by
  have h := congrArg (fun x : ℝ => x⁻¹) (density_eq_prime_product hn)
  dsimp only at h
  rw [density_eq_totient, inv_div, ← prod_inv_distrib] at h
  rw [h]
  apply prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  simpa only [pow_one] using (reciprocal_power_factor_eq hp0 1).symm

theorem jNumeratorKernel_totient (M n : ℕ) :
    jNumeratorKernel M n = if Squarefree n ∧ n.Coprime M then (n : ℝ) / n.totient else 0 := by
  classical
  rw [jNumeratorKernel_apply]
  split_ifs with h
  · exact prod_prime_ratio_eq_div_totient h.1.ne_zero
  · rfl

theorem jNumeratorKernel_div (M n : ℕ) :
    jNumeratorKernel M n / (n : ℝ) =
      if Squarefree n ∧ n.Coprime M then 1 / (n.totient : ℝ) else 0 := by
  classical
  rw [jNumeratorKernel_totient]
  split_ifs with h
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have ht : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h.1.ne_zero)).ne'
    field_simp [hn, ht]
    ring
  · simp

theorem selbergJ_eq_jNumerator_sum (M N : ℕ) :
    selbergJ (sieveSupport M N) = ∑ n ∈ Icc 1 N, jNumeratorKernel M n / (n : ℝ) := by
  classical
  have hs : (∑ n ∈ Icc 1 N, jNumeratorKernel M n / (n : ℝ)) =
      ∑ n ∈ range (N + 1), jNumeratorKernel M n / (n : ℝ) := by
    rw [← Nat.Ico_succ_right, sum_Ico_eq_sub _ (by omega)]
    simp
  rw [hs, selbergJ, sieveSupport, sum_filter]
  apply sum_congr rfl
  intro n _
  rw [jNumeratorKernel_div]
  split_ifs with h
  · have hμ : (moebius n : ℝ) ^ 2 = 1 := by
      have hh := moebius_sq (n := n)
      rw [if_pos h.1] at hh
      exact_mod_cast hh
    rw [hμ]
  · rfl

noncomputable def jSum (M : ℕ) (W : ℝ) : ℝ := selbergJ (sieveSupport M ⌊W⌋₊)

noncomputable def jCount (M : ℕ) (W : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊W⌋₊, jNumeratorKernel M n

theorem jSum_eq_sum (M : ℕ) (W : ℝ) :
    jSum M W = ∑ n ∈ Icc 1 ⌊W⌋₊, jNumeratorKernel M n / (n : ℝ) :=
  selbergJ_eq_jNumerator_sum M _

theorem jCount_eq_support_sum (M : ℕ) (W : ℝ) :
    jCount M W = ∑ n ∈ sieveSupport M ⌊W⌋₊, (n : ℝ) / n.totient := by
  classical
  rw [jCount, sum_positive_eq_sum_range, sieveSupport, sum_filter]
  simp only [jNumeratorKernel_totient]

theorem jCount_nat (M N : ℕ) :
    jCount M (N : ℝ) = ∑ n ∈ range (N + 1), jNumeratorKernel M n := by
  rw [jCount, Nat.floor_natCast, sum_positive_eq_sum_range]

theorem jCount_nat_zero (M : ℕ) : jCount M 0 = 0 := by simp [jCount]

theorem jCount_nat_succ (M N : ℕ) :
    jCount M ((N + 1 : ℕ) : ℝ) = jCount M (N : ℝ) + jNumeratorKernel M (N + 1) := by
  rw [jCount_nat, jCount_nat, sum_range_succ]

theorem jSum_nat_succ (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) = jSum M (N : ℝ) + jNumeratorKernel M (N + 1) / (N + 1 : ℕ) := by
  simp only [jSum_eq_sum, Nat.floor_natCast]
  rw [sum_Icc_succ_top (by omega)]

theorem jCount_convolution (M : ℕ) (W : ℝ) :
    jCount M W = ∑ d ∈ Icc 1 ⌊W⌋₊, jWeight M d * squarefreeCount M (W / d) := by
  rw [jCount, ← jNumerator_convolution, mul_comm, sum_dirichlet_convolution]
  simp only [sum_squarefreeKernel, squarefreeCount, Nat.floor_div_natCast]

end BrunTitchmarsh
