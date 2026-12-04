import Subcubic.SelbergDivisorSums

/-! Exact absolute mass for the explicit one-dimensional Selberg weights.
Optimality and the quadratic sieve bound are separate obligations. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddSelbergUpsilon (W : ℝ) : ℝ :=
  ∑ N ∈ oddRadicals W, ∏ p ∈ N.primeFactors, ((p:ℝ)+1)/(p-1:ℕ)

noncomputable def oddSelbergWeight (W : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d:ℝ)*(d:ℝ)/oddSelbergDenominator W *
    ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N), (N.totient:ℝ)⁻¹

theorem oddSelbergUpsilon_nonneg (W : ℝ) : 0 ≤ oddSelbergUpsilon W := by
  apply Finset.sum_nonneg
  intro N hN
  exact Finset.prod_nonneg (fun p _ => by positivity)

theorem selberg_weight_inner_nonneg (W : ℝ) (d : ℕ) :
    0 ≤ ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N), (N.totient:ℝ)⁻¹ :=
  Finset.sum_nonneg (fun N _ => by positivity)

theorem oddSelbergWeight_eq_zero_of_not_mem {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ oddRadicals W) : oddSelbergWeight W d = 0 := by
  have he : (oddRadicals W).filter (fun N => d ∣ N) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro N hN hdiv
    exact hd (oddRadicals_divisor_closed hW hN hdiv)
  simp [oddSelbergWeight, he]

theorem oddSelbergWeight_one {W : ℝ} (hW : 1 ≤ W) : oddSelbergWeight W 1 = 1 := by
  have hJ : oddSelbergDenominator W ≠ 0 := ne_of_gt (by
    have := oddSelbergDenominator_one_le hW
    linarith)
  simp only [oddSelbergWeight, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    Nat.cast_one, one_mul, Nat.one_dvd, Finset.filter_true_of_mem (fun _ _ => trivial),
    ← oddSelbergDenominator_eq_sum]
  exact one_div_mul_cancel hJ

theorem oddSelbergWeight_abs {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ oddRadicals W) :
    |oddSelbergWeight W d| = (d:ℝ)/oddSelbergDenominator W *
      ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N), (N.totient:ℝ)⁻¹ := by
  have hs := ((mem_oddRadicals hW).mp hd).2.2.2
  have hmu : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  simp only [oddSelbergWeight, abs_mul, abs_div, hmu, one_mul,
    abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    abs_of_nonneg (oddSelbergDenominator_nonneg W),
    abs_of_nonneg (selberg_weight_inner_nonneg W d)]

theorem oddSelbergWeight_abs_sum {W : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|) =
      oddSelbergUpsilon W / oddSelbergDenominator W := by
  calc
    (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|) =
        ∑ d ∈ oddRadicals W, ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N),
          (d:ℝ)/(N.totient:ℝ)/oddSelbergDenominator W := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [oddSelbergWeight_abs hW hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      ring
    _ = ∑ N ∈ oddRadicals W, ∑ d ∈ N.divisors,
          (d:ℝ)/(N.totient:ℝ)/oddSelbergDenominator W :=
      oddRadicals_sum_multiples hW _
    _ = oddSelbergUpsilon W / oddSelbergDenominator W := by
      unfold oddSelbergUpsilon
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro N hN
      rw [← Finset.sum_div, ← Finset.sum_div,
        squarefree_divisor_totient_sum ((mem_oddRadicals hW).mp hN).2.2.2]

end Subcubic
