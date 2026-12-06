import BrunTitchmarsh.SquarefreeInclusionExclusion
import BrunTitchmarsh.PrimeProductRemoval
import BrunTitchmarsh.UpsilonDensity

/-! Absolute convergence and exact leading coefficient for the squarefree
inclusion-exclusion sum. The Möbius series is evaluated using proved Euler
products and ζ(2), including finite wheel-prime removal.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem abs_wheelMoebius_le_one (M n : ℕ) : |wheelMoebius M n| ≤ 1 := by
  rw [wheelMoebius, coprimeRestriction_apply]
  split_ifs
  · change |(moebius n : ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n := n))
  · norm_num

theorem wheelMoebius_one (M : ℕ) : wheelMoebius M 1 = 1 := by
  rw [wheelMoebius, coprimeRestriction_apply, if_pos (Nat.coprime_one_left M)]
  norm_num

theorem wheelMoebius_abs_div_sq_summable (M : ℕ) :
    Summable (fun d : ℕ => |wheelMoebius M d| / (d : ℝ) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun d => by positivity)
    (fun d => div_le_div_of_nonneg_right (abs_wheelMoebius_le_one M d) (sq_nonneg _))
  exact Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)

theorem wheelMoebius_div_sq_summable (M : ℕ) :
    Summable (fun d : ℕ => wheelMoebius M d / (d : ℝ) ^ 2) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
    wheelMoebius_abs_div_sq_summable M

theorem wheelMoebius_local_hasSum (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => wheelMoebius M (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ 2)
      (if p.Coprime M then 1 - 1 / (p : ℝ) ^ 2 else 1) := by
  classical
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := ({0, 1} : Finset ℕ))
    (f := fun k : ℕ => wheelMoebius M (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ 2) (by
      intro k hk
      have hk0 : k ≠ 0 := fun h => hk (by simp [h])
      have hk1 : k ≠ 1 := fun h => hk (by simp [h])
      rw [wheelMoebius, coprimeRestriction_apply]
      have hμ : moebius (p ^ k) = 0 := by rw [moebius_apply_prime_pow hp hk0, if_neg hk1]
      split_ifs <;> simp [intCoe_apply, hμ])
  simp only [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, wheelMoebius_one,
    Nat.cast_one, one_pow, div_one] at h
  have hpval : wheelMoebius M p = if p.Coprime M then -1 else 0 := by
    rw [wheelMoebius, coprimeRestriction_apply]
    simp only [intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
  rw [hpval] at h
  convert h using 1
  split_ifs <;> ring

theorem wheelMoebius_eulerProduct (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 - 1 / (p : ℝ) ^ 2 else 1)
      (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) := by
  have hmult : (wheelMoebius M).IsMultiplicative :=
    coprimeRestriction_multiplicative M isMultiplicative_moebius.intCast
  have hnorm : Summable (fun d : ℕ => ‖wheelMoebius M d / (d : ℝ) ^ 2‖) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      wheelMoebius_abs_div_sq_summable M
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      wheelMoebius M (m * n) / (m * n : ℕ) ^ 2 =
        (wheelMoebius M m / (m : ℝ) ^ 2) * (wheelMoebius M n / (n : ℝ) ^ 2) := by
    intro m n hmn
    rw [hmult.map_mul_of_coprime hmn, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  have h := EulerProduct.eulerProduct_hasProd
    (f := fun d : ℕ => wheelMoebius M d / (d : ℝ) ^ 2)
    (by simp [wheelMoebius_one]) hmul hnorm (by simp)
  convert h using 1
  funext p
  exact (wheelMoebius_local_hasSum M p.property).tsum_eq.symm

theorem wheelMoebius_sum_one :
    (∑' d : ℕ, wheelMoebius 1 d / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have h := (wheelMoebius_eulerProduct 1).mul zeta_two_eulerProduct
  have heq : (fun p : Nat.Primes =>
      (if (p : ℕ).Coprime 1 then 1 - 1 / (p : ℝ) ^ 2 else 1) *
        (1 - 1 / (p : ℝ) ^ 2)⁻¹) = (fun _ : Nat.Primes => (1 : ℝ)) := by
    funext p
    rw [if_pos (Nat.coprime_one_right _)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hne : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      have hlt : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hp2
      linarith
    exact mul_inv_cancel₀ hne
  rw [heq] at h
  have hv := h.unique hasProd_one
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  apply mul_right_cancel₀ hpi
  rw [hv]
  field_simp

theorem wheelMoebius_sum_eq {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hfull : HasProd (fun p : Nat.Primes => 1 - 1 / (p : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
    have h := wheelMoebius_eulerProduct 1
    rw [wheelMoebius_sum_one] at h
    convert h using 1
    funext p
    exact (if_pos (Nat.coprime_one_right _)).symm
  have h := wheel_prime_product_restore (F := fun p : ℕ => 1 - 1 / (p : ℝ) ^ 2)
    hM (wheelMoebius_eulerProduct M) hfull
  have hprod : (∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) ≠ 0 := by
    apply ne_of_gt
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hp2)
  rw [prod_inv_distrib, ← div_eq_mul_inv]
  exact (eq_div_iff hprod).mpr h

/-- The leading coefficient in squarefree inclusion-exclusion is exactly A_sqf. -/
theorem density_mul_wheelMoebius_sum {M : ℕ} (hM : M ≠ 0) :
    density M * (∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2) = squarefreeDensity M := by
  rw [wheelMoebius_sum_eq hM, density_eq_prime_product hM, squarefreeDensity]
  calc
    _ = (6 / Real.pi ^ 2) * ∏ p ∈ M.primeFactors,
        ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
      rw [prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      apply prod_congr rfl
      intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hpplus : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [reciprocal_power_factor_eq hp0, reciprocal_one_add_inv_eq hp0]
      field_simp
      ring

end BrunTitchmarsh
