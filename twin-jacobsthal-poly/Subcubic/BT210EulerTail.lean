import Subcubic.BT210ConvolutionArithmetic
import Subcubic.BT210EulerCertificate
import BrunTitchmarsh.FiniteEulerTail
import BrunTitchmarsh.ThreeHalvesTail
import BrunTitchmarsh.Wheel210ProductTail

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem inv_mul_sqrt_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    1 / (y * Real.sqrt y) ≤ 1 / (x * Real.sqrt x) := by
  apply BrunTitchmarsh.inv_mul_sqrt_antitone <;> assumption

theorem inv_mul_sqrt_step {x : ℝ} (hx : 0 < x) :
    1 / ((x + 1) * Real.sqrt (x + 1)) ≤
      2 * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) := by
  apply BrunTitchmarsh.inv_mul_sqrt_step <;> assumption

theorem sum_inv_mul_sqrt_shift_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, 1 / (((k + (N + 1) : ℕ) : ℝ) * Real.sqrt (k + (N + 1) : ℕ))) ≤
      2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := by
  apply BrunTitchmarsh.sum_inv_mul_sqrt_shift_le <;> assumption

theorem summable_inv_mul_sqrt :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.sqrt n)) := by
  apply BrunTitchmarsh.summable_inv_mul_sqrt <;> assumption

theorem inv_mul_sqrt_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, 1 / (((k + (N + 1) : ℕ) : ℝ) * Real.sqrt (k + (N + 1) : ℕ))) ≤
      2 / Real.sqrt N := by
  apply BrunTitchmarsh.inv_mul_sqrt_tail_le <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem sum_range_blocks (f : ℕ → ℝ) (Q K : ℕ) :
    (∑ i ∈ range (Q * K), f i) = ∑ k ∈ range K, ∑ r ∈ range Q, f (Q * k + r) := by
  apply BrunTitchmarsh.sum_range_blocks <;> assumption

theorem indicator_div_mul_sqrt_summable (M : ℕ) :
    Summable (fun n : ℕ => (unitIndicator M n : ℝ) / ((n : ℝ) * Real.sqrt n)) := by
  apply BrunTitchmarsh.indicator_div_mul_sqrt_summable <;> assumption

theorem wheel210_weighted_block (k : ℕ) :
    (∑ r ∈ range 210, (unitIndicator 210 (210 * k + r + 2101) : ℝ) /
      (((210 * k + r + 2101 : ℕ) : ℝ) * Real.sqrt (210 * k + r + 2101 : ℕ))) ≤
      (48 / (210 * Real.sqrt 210)) * (1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt (k + 10 : ℕ))) := by
  apply BrunTitchmarsh.wheel210_weighted_block <;> assumption

theorem wheel210_three_halves_tail :
    (∑' k : ℕ, (unitIndicator 210 (k + 2101) : ℝ) /
      (((k + 2101 : ℕ) : ℝ) * Real.sqrt (k + 2101 : ℕ))) ≤ (8 / 735 : ℝ) := by
  apply BrunTitchmarsh.wheel210_three_halves_tail <;> assumption

theorem convolution_local_factor_le_21_10 {n : ℕ} (hn : 2100 < n) :
    2 / (((n : ℝ) - 1) * (Real.sqrt n - 1)) ≤
      (21 / 10 : ℝ) / ((n : ℝ) * Real.sqrt n) := by
  apply BrunTitchmarsh.convolution_local_factor_le_21_10 <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem finite_tail_sum_le {g : ℕ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n)
    {N : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, N ≤ n) :
    (∑ n ∈ s, g n) ≤ ∑' k : ℕ, g (k + N) := by
  apply BrunTitchmarsh.finite_tail_sum_le <;> assumption

theorem wheel210_finite_tail_increment (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2100 < n ∧ n.Coprime 210) :
    (∑ n ∈ s, 2 / (((n : ℝ) - 1) * (Real.sqrt n - 1))) ≤ (4 / 175 : ℝ) := by
  apply BrunTitchmarsh.wheel210_finite_tail_increment <;> assumption

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  apply BrunTitchmarsh.exp_le_inv_one_sub <;> assumption

theorem wheel210_finite_tail_product (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2100 < n ∧ n.Coprime 210) :
    (∏ n ∈ s, halfEulerFactor n) ≤ (175 / 171 : ℝ) := by
  apply BrunTitchmarsh.wheel210_finite_tail_product <;> assumption

end Subcubic.Wheel210.BT
