import Subcubic.BT210ConvolutionArithmetic
import Subcubic.BT210ConvolutionMean
import Subcubic.Wheel210Certificates
import BrunTitchmarsh.ReciprocalSquareTail
import BrunTitchmarsh.SharpSquarefreeEnvelope
import BrunTitchmarsh.Squarefree210
import BrunTitchmarsh.SquarefreeEnvelope
import BrunTitchmarsh.SquarefreeJumpTransfer
import BrunTitchmarsh.WeightedTail
import BrunTitchmarsh.WheelSquareTail

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem inv_sq_le_inv_sub_inv {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  apply BrunTitchmarsh.inv_sq_le_inv_sub_inv <;> assumption

theorem sum_inv_sq_shift_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤
      1 / (N : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
  apply BrunTitchmarsh.sum_inv_sq_shift_le <;> assumption

theorem reciprocal_square_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  apply BrunTitchmarsh.reciprocal_square_tail_le <;> assumption

theorem abs_tail_le_inv {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ 1 / (n : ℝ) ^ 2) {N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, f (k + (N + 1))| ≤ 1 / (N : ℝ) := by
  apply BrunTitchmarsh.abs_tail_le_inv <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem sum_range_mul_by_parts (a w : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ range K, a k * w k) =
      (∑ k ∈ range K, a k) * w K +
        ∑ k ∈ range K, (∑ j ∈ range (k + 1), a j) * (w k - w (k + 1)) := by
  apply BrunTitchmarsh.sum_range_mul_by_parts <;> assumption

theorem sum_range_mul_le_of_prefix_le {a b w : ℕ → ℝ} (K : ℕ)
    (hp : ∀ n, (∑ k ∈ range n, a k) ≤ ∑ k ∈ range n, b k)
    (hw0 : ∀ n, 0 ≤ w n) (hw : ∀ n, w (n + 1) ≤ w n) :
    (∑ k ∈ range K, a k * w k) ≤ ∑ k ∈ range K, b k * w k := by
  apply BrunTitchmarsh.sum_range_mul_le_of_prefix_le <;> assumption

theorem reciprocal_square_shift_antitone {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    1 / ((k + 1 + N : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + N : ℕ) : ℝ) ^ 2 := by
  apply BrunTitchmarsh.reciprocal_square_shift_antitone <;> assumption

theorem reciprocal_square_real_start {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    1 / x + (x - t) / x ^ 2 ≤ 1 / t := by
  apply BrunTitchmarsh.reciprocal_square_real_start <;> assumption

theorem weighted_reciprocal_square_tail {a : ℕ → ℝ} {N : ℕ} {ρ D t : ℝ}
    (ht : 0 < t) (htN : t ≤ (N + 1 : ℕ)) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hp : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ range K, a k) ≤ ρ * ((K + N : ℕ) - t) + D)
    (hs : Summable (fun k : ℕ => a k / ((k + (N + 1) : ℕ) : ℝ) ^ 2)) :
    (∑' k : ℕ, a k / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ ρ / t + D / t ^ 2 := by
  apply BrunTitchmarsh.weighted_reciprocal_square_tail <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem density_nonneg (M : ℕ) : 0 ≤ density M := by
  apply BrunTitchmarsh.density_nonneg <;> assumption

theorem squarefreeCount_inclusion_exclusion_unrestricted (M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    squarefreeCount M X = ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊,
      wheelMoebius M b * realCount M (X / (b : ℝ) ^ 2) := by
  apply BrunTitchmarsh.squarefreeCount_inclusion_exclusion_unrestricted <;> assumption

theorem squarefreeCount_finite_error {M : ℕ} {B X : ℝ} (hX : 0 ≤ X)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) :
    |squarefreeCount M X - density M * X *
      (∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, wheelMoebius M b / (b : ℝ) ^ 2)| ≤
        B * (⌊Real.sqrt X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.squarefreeCount_finite_error <;> assumption

theorem wheelMoebius_abs_tail {M N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, wheelMoebius M (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2| ≤
      1 / (N : ℝ) := by
  apply BrunTitchmarsh.wheelMoebius_abs_tail <;> assumption

theorem real_div_floor_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    X / (⌊Real.sqrt X⌋₊ : ℝ) ≤ 2 * Real.sqrt X := by
  apply BrunTitchmarsh.real_div_floor_sqrt_le <;> assumption

theorem squarefreeCount_error_of_wheel {M : ℕ} (hM : M ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B + 2 * density M) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_error_of_wheel <;> assumption

theorem squarefreeCount_210_error {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤ (69 / 35 : ℝ) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error <;> assumption

theorem upsilonSum_210_error {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤
      max (69 / 35 : ℝ) (squarefreeDensity 210) * Real.sqrt W * convolutionHalfMass 210 := by
  apply BrunTitchmarsh.upsilonSum_210_error <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem indicator_le_one (M n : ℕ) : unitIndicator M n ≤ 1 := by
  apply BrunTitchmarsh.indicator_le_one <;> assumption

theorem abs_wheelMoebius_le_indicator (M n : ℕ) :
    |wheelMoebius M n| ≤ (unitIndicator M n : ℝ) := by
  apply BrunTitchmarsh.abs_wheelMoebius_le_indicator <;> assumption

theorem sum_indicator_Icc (M N : ℕ) :
    (∑ n ∈ Icc 1 N, (unitIndicator M n : ℝ)) = (prefixCount M N : ℝ) := by
  apply BrunTitchmarsh.sum_indicator_Icc <;> assumption

theorem sum_indicator_shift (M N K : ℕ) :
    (∑ k ∈ range K, (unitIndicator M (k + (N + 1)) : ℝ)) =
      realCount M ((K + N : ℕ) : ℝ) - realCount M (N : ℝ) := by
  apply BrunTitchmarsh.sum_indicator_shift <;> assumption

theorem indicator_div_sq_summable (M : ℕ) :
    Summable (fun n : ℕ => (unitIndicator M n : ℝ) / (n : ℝ) ^ 2) := by
  apply BrunTitchmarsh.indicator_div_sq_summable <;> assumption

theorem wheel_reciprocal_square_tail {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x : ℝ, 0 ≤ x → |realError M x| ≤ B) {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, (unitIndicator M (k + (⌊t⌋₊ + 1)) : ℝ) /
      ((k + (⌊t⌋₊ + 1) : ℕ) : ℝ) ^ 2) ≤ density M / t + 2 * B / t ^ 2 := by
  apply BrunTitchmarsh.wheel_reciprocal_square_tail <;> assumption

theorem wheelMoebius_abs_tail_of_discrepancy {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x : ℝ, 0 ≤ x → |realError M x| ≤ B) {t : ℝ} (ht : 0 < t) :
    |∑' k : ℕ, wheelMoebius M (k + (⌊t⌋₊ + 1)) /
      ((k + (⌊t⌋₊ + 1) : ℕ) : ℝ) ^ 2| ≤ density M / t + 2 * B / t ^ 2 := by
  apply BrunTitchmarsh.wheelMoebius_abs_tail_of_discrepancy <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem squarefreeCount_finite_error_density {M : ℕ} {B X : ℝ} (hX : 0 ≤ X)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) :
    |squarefreeCount M X - density M * X *
      (∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, wheelMoebius M b / (b : ℝ) ^ 2)| ≤
        B * realCount M (Real.sqrt X) := by
  apply BrunTitchmarsh.squarefreeCount_finite_error_density <;> assumption

theorem squarefreeCount_error_sharp {M : ℕ} (hM : M ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) {X : ℝ} (hX : 0 < X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B * density M + density M ^ 2) * Real.sqrt X + B ^ 2 + 2 * density M * B := by
  apply BrunTitchmarsh.squarefreeCount_error_sharp <;> assumption

theorem squarefreeCount_error_above_cutoff {M : ℕ} (hM : M ≠ 0) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B)
    {X : ℝ} (hX : R ^ 2 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B * density M + density M ^ 2 + (B ^ 2 + 2 * density M * B) / R) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_error_above_cutoff <;> assumption

theorem squarefreeCount_210_error_sharp {X : ℝ} (hX : 0 < X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (488 / 1225 : ℝ) * Real.sqrt X + 3657 / 1225 := by
  apply BrunTitchmarsh.squarefreeCount_210_error_sharp <;> assumption

theorem squarefreeCount_210_error_ge_40000 {X : ℝ} (hX : 40000 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (101257 / 245000 : ℝ) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error_ge_40000 <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem abs_le_mul_sqrt_of_sq_le {z κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x)
    (h : z ^ 2 ≤ κ ^ 2 * x) : |z| ≤ κ * Real.sqrt x := by
  apply BrunTitchmarsh.abs_le_mul_sqrt_of_sq_le <;> assumption

theorem sqrt_error_between_endpoints {c A κ a x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x)
    (hlo : a ≤ x) (hhi : x ≤ a + 1)
    (hl : (c - A * a) ^ 2 ≤ κ ^ 2 * a)
    (hu : (c - A * (a + 1)) ^ 2 ≤ κ ^ 2 * (a + 1)) :
    |c - A * x| ≤ κ * Real.sqrt x := by
  apply BrunTitchmarsh.sqrt_error_between_endpoints <;> assumption

theorem squarefreeCount_error_of_jump_certificate {M L : ℕ} {A κ : ℝ}
    (hκ : 0 ≤ κ)
    (hc : ∀ n : ℕ, 1 ≤ n → n < L →
      (((sieveSupport M n).card : ℝ) - A * n) ^ 2 ≤ κ ^ 2 * n ∧
      (((sieveSupport M n).card : ℝ) - A * (n + 1)) ^ 2 ≤ κ ^ 2 * (n + 1))
    {X : ℝ} (hX : 1 ≤ X) (hXL : X < L) :
    |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_error_of_jump_certificate <;> assumption

theorem squared_error_coefficient_interpolation {c n A l u : ℝ}
    (hn : 1 ≤ n) (hl : l ≤ A) (hu : A ≤ u) (hlu : l < u)
    (hleft : (c - l * n) ^ 2 ≤ (1 - l) ^ 2 * n)
    (hright : (c - u * n) ^ 2 ≤ (1 - u) ^ 2 * n) :
    (c - A * n) ^ 2 ≤ (1 - A) ^ 2 * n := by
  apply BrunTitchmarsh.squared_error_coefficient_interpolation <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias finiteSquarefree := BrunTitchmarsh.finiteSquarefree
theorem finiteSquarefree_iff (n : ℕ) : finiteSquarefree n ↔ Squarefree n := by
  apply BrunTitchmarsh.finiteSquarefree_iff <;> assumption

noncomputable alias squarefreePrefix := BrunTitchmarsh.squarefreePrefix
theorem squarefreePrefix_eq_card (M N : ℕ) :
    squarefreePrefix M N = (sieveSupport M N).card := by
  apply BrunTitchmarsh.squarefreePrefix_eq_card <;> assumption

theorem squarefreeDensity_210 : squarefreeDensity 210 = 35 / (16 * Real.pi ^ 2) := by
  apply BrunTitchmarsh.squarefreeDensity_210 <;> assumption

theorem squarefreeDensity_210_bounds :
    (11 / 50 : ℝ) ≤ squarefreeDensity 210 ∧ squarefreeDensity 210 ≤ 9 / 40 := by
  apply BrunTitchmarsh.squarefreeDensity_210_bounds <;> assumption

theorem squarefree_210_jump_certificate : ∀ n : Fin 64, 1 ≤ (n : ℕ) →
    (50 * (squarefreePrefix 210 n : ℤ) - 11 * (n : ℕ)) ^ 2 ≤ 39 ^ 2 * (n : ℕ) ∧
    (50 * (squarefreePrefix 210 n : ℤ) - 11 * ((n : ℕ) + 1)) ^ 2 ≤ 39 ^ 2 * ((n : ℕ) + 1) ∧
    (40 * (squarefreePrefix 210 n : ℤ) - 9 * (n : ℕ)) ^ 2 ≤ 31 ^ 2 * (n : ℕ) ∧
    (40 * (squarefreePrefix 210 n : ℤ) - 9 * ((n : ℕ) + 1)) ^ 2 ≤ 31 ^ 2 * ((n : ℕ) + 1) := by
  apply BrunTitchmarsh.squarefree_210_jump_certificate <;> assumption

theorem squarefree_210_jump_bounds {n : ℕ} (hn : 1 ≤ n) (hn64 : n < 64) :
    (((sieveSupport 210 n).card : ℝ) - squarefreeDensity 210 * n) ^ 2 ≤
      (1 - squarefreeDensity 210) ^ 2 * n ∧
    (((sieveSupport 210 n).card : ℝ) - squarefreeDensity 210 * (n + 1)) ^ 2 ≤
      (1 - squarefreeDensity 210) ^ 2 * (n + 1) := by
  apply BrunTitchmarsh.squarefree_210_jump_bounds <;> assumption

theorem squarefreeCount_210_error_lt_64 {X : ℝ} (hX : 1 ≤ X) (h64 : X < 64) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error_lt_64 <;> assumption

theorem squarefreeCount_210_error_ge_64 {X : ℝ} (hX : 64 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error_ge_64 <;> assumption

theorem squarefreeCount_210_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error_optimal <;> assumption

theorem squarefreeCount_210_one : squarefreeCount 210 1 = 1 := by
  apply BrunTitchmarsh.squarefreeCount_210_one <;> assumption

theorem squarefreeCount_210_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      κ * Real.sqrt X) ↔ 1 - squarefreeDensity 210 ≤ κ := by
  apply BrunTitchmarsh.squarefreeCount_210_error_constant_iff <;> assumption

theorem squarefree_210_kappa_lt :
    1 - squarefreeDensity 210 < (19459 / 25000 : ℝ) := by
  apply BrunTitchmarsh.squarefree_210_kappa_lt <;> assumption

theorem squarefreeCount_210_error_rational {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (19459 / 25000 : ℝ) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_210_error_rational <;> assumption

theorem upsilonSum_210_error_optimal_squarefree {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤
      (1 - squarefreeDensity 210) * Real.sqrt W * convolutionHalfMass 210 := by
  apply BrunTitchmarsh.upsilonSum_210_error_optimal_squarefree <;> assumption

end Subcubic.Wheel210.BT
