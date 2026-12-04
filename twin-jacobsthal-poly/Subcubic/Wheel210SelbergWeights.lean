import Subcubic.Wheel210SelbergSupport

/-! Normalization and exact absolute mass for the conditioned weights. -/
namespace Subcubic.Wheel210
open scoped BigOperators

noncomputable def selbergWeight (W z : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)*(d : ℝ)/selbergDenominator W z *
    ∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N), (N.totient : ℝ)⁻¹

theorem selbergWeight_inner_nonneg (W z : ℝ) (d : ℕ) :
    0 ≤ ∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N), (N.totient : ℝ)⁻¹ :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem selbergWeight_eq_zero_of_not_mem {W z : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ conditionedRadicals W z) : selbergWeight W z d = 0 := by
  have he : (conditionedRadicals W z).filter (fun N => d ∣ N) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro N hN hdiv
    exact hd (conditionedRadicals_divisor_closed hW hN hdiv)
  simp [selbergWeight, he]

theorem selbergWeight_one {W z : ℝ} (hW : 1 ≤ W) : selbergWeight W z 1 = 1 := by
  have hJ : selbergDenominator W z ≠ 0 := ne_of_gt (by
    have := selbergDenominator_one_le (z := z) hW
    linarith)
  simp only [selbergWeight, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    Nat.cast_one, one_mul, Nat.one_dvd, Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact one_div_mul_cancel hJ

theorem selbergWeight_abs {W z : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ conditionedRadicals W z) :
    |selbergWeight W z d| = (d : ℝ)/selbergDenominator W z *
      ∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N), (N.totient : ℝ)⁻¹ := by
  have hs := ((mem_conditionedRadicals hW).mp hd).2.2.1
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  simp only [selbergWeight, abs_mul, abs_div, hmu, one_mul,
    abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
    abs_of_nonneg (selbergDenominator_nonneg W z),
    abs_of_nonneg (selbergWeight_inner_nonneg W z d)]

theorem selbergWeight_abs_sum {W z : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ conditionedRadicals W z, |selbergWeight W z d|) =
      conditionedUpsilon W z / selbergDenominator W z := by
  calc
    (∑ d ∈ conditionedRadicals W z, |selbergWeight W z d|) =
        ∑ d ∈ conditionedRadicals W z,
          ∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N),
            (d : ℝ)/(N.totient : ℝ)/selbergDenominator W z := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [selbergWeight_abs hW hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      ring
    _ = ∑ N ∈ conditionedRadicals W z, ∑ d ∈ N.divisors,
          (d : ℝ)/(N.totient : ℝ)/selbergDenominator W z :=
      conditionedRadicals_sum_multiples hW _
    _ = conditionedUpsilon W z / selbergDenominator W z := by
      unfold conditionedUpsilon
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro N hN
      rw [← Finset.sum_div, ← Finset.sum_div,
        squarefree_divisor_totient_sum ((mem_conditionedRadicals hW).mp hN).2.2.1]

theorem selbergWeight_abs_sum_odd {W z : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ oddRadicals W, |selbergWeight W z d|) =
      conditionedUpsilon W z / selbergDenominator W z := by
  rw [← selbergWeight_abs_sum hW]
  symm
  apply Finset.sum_subset (conditionedRadicals_subset_odd W z)
  intro d _ hd
  rw [selbergWeight_eq_zero_of_not_mem hW hd, abs_zero]

theorem selbergWeight_abs_sum_le {W z : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ oddRadicals W, |selbergWeight W z d|) ≤
      selbergUpsilon W / selbergDenominator W z := by
  rw [selbergWeight_abs_sum_odd hW]
  exact div_le_div_of_nonneg_right (conditionedUpsilon_le W z)
    (selbergDenominator_nonneg W z)

end Subcubic.Wheel210
