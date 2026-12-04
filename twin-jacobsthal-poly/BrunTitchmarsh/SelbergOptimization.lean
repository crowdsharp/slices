import BrunTitchmarsh.SelbergDiagonal

/-! Exact square completion for the arithmetic Selberg quadratic form.
The optimizer is reconstructed in `OptimalWeights.lean`.
-/
namespace BrunTitchmarsh
open Finset

noncomputable def selbergJ (D : Finset ℕ) : ℝ :=
  ∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) ^ 2 / r.totient

theorem selbergJ_pos {D : Finset ℕ} (h1 : 1 ∈ D) : 0 < selbergJ D := by
  unfold selbergJ
  apply sum_pos'
  · intro r _
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · refine ⟨1, h1, ?_⟩
    norm_num

theorem diagonal_square_completion {D : Finset ℕ} (hpos : ∀ d ∈ D, d ≠ 0)
    (hJ : selbergJ D ≠ 0) (y : ℕ → ℝ)
    (hnorm : (∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) * y r) = 1) :
    (∑ r ∈ D, (r.totient : ℝ) *
      (y r - (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) ^ 2) =
      (∑ r ∈ D, (r.totient : ℝ) * (y r) ^ 2) - 1 / selbergJ D := by
  have ht : ∀ r ∈ D,
      (r.totient : ℝ) *
        (y r - (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) ^ 2 =
      (r.totient : ℝ) * (y r) ^ 2 - (2 / selbergJ D) * ((ArithmeticFunction.moebius r : ℝ) * y r) +
        (1 / (selbergJ D) ^ 2) * ((ArithmeticFunction.moebius r : ℝ) ^ 2 / r.totient) := by
    intro r hr
    have hp : (r.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hpos r hr))).ne'
    field_simp
    ring
  rw [sum_congr rfl ht]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm]
  change _ - _ * 1 + (1 / (selbergJ D) ^ 2) * selbergJ D = _
  field_simp
  ring

theorem selbergEnergy_gap {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ d ∈ D, d ≠ 0) (h1 : 1 ∈ D) {w : ℕ → ℝ} (hw : w 1 = 1) :
    selbergEnergy D w - 1 / selbergJ D =
      ∑ r ∈ D, (r.totient : ℝ) *
        (divisorTransform D w r -
          (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) ^ 2 := by
  rw [selbergEnergy_diagonal hD hpos]
  symm
  apply diagonal_square_completion hpos (selbergJ_pos h1).ne'
  rw [moebius_transform_constraint hD hpos h1, hw]

theorem selbergEnergy_lower_bound {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ d ∈ D, d ≠ 0) (h1 : 1 ∈ D) {w : ℕ → ℝ} (hw : w 1 = 1) :
    1 / selbergJ D ≤ selbergEnergy D w := by
  have hgap := selbergEnergy_gap hD hpos h1 hw
  have hn : 0 ≤ ∑ r ∈ D, (r.totient : ℝ) *
      (divisorTransform D w r -
        (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) ^ 2 :=
    sum_nonneg (fun r _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  linarith

theorem selbergEnergy_eq_of_transform {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ d ∈ D, d ≠ 0) (h1 : 1 ∈ D) {w : ℕ → ℝ} (hw : w 1 = 1)
    (htransform : ∀ r ∈ D, divisorTransform D w r =
      (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) :
    selbergEnergy D w = 1 / selbergJ D := by
  have hgap := selbergEnergy_gap hD hpos h1 hw
  have hz : (∑ r ∈ D, (r.totient : ℝ) *
      (divisorTransform D w r -
        (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D)) ^ 2) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [htransform r hr]
    ring
  rw [hz] at hgap
  linarith

end BrunTitchmarsh
