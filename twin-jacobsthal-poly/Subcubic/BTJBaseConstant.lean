import Subcubic.BTJAsymptotics
import BrunTitchmarsh.HarmonicScaling
import BrunTitchmarsh.JBaseConstant
import BrunTitchmarsh.JBaseConvolution
import BrunTitchmarsh.JBaseSummability
import BrunTitchmarsh.ThreeQuarterWeight

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
noncomputable alias jBaseWeight := BrunTitchmarsh.jBaseWeight
theorem jBaseWeight_multiplicative : jBaseWeight.IsMultiplicative := by
  apply BrunTitchmarsh.jBaseWeight_multiplicative <;> assumption

theorem jBaseWeight_one : jBaseWeight 1 = 1 := by
  apply BrunTitchmarsh.jBaseWeight_one <;> assumption

theorem jBaseWeight_convolution :
    (zeta : ArithmeticFunction ℝ) * jBaseWeight = jNumeratorKernel 1 := by
  apply BrunTitchmarsh.jBaseWeight_convolution <;> assumption

theorem moebius_convolve_prime_pow (g : ArithmeticFunction ℝ) {p k : ℕ} (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℝ) * g) (p ^ (k + 1)) =
      g (p ^ (k + 1)) - g (p ^ k) := by
  apply BrunTitchmarsh.moebius_convolve_prime_pow <;> assumption

theorem jBaseWeight_prime (p : ℕ) (hp : p.Prime) :
    jBaseWeight p = 1 / ((p : ℝ) - 1) := by
  apply BrunTitchmarsh.jBaseWeight_prime <;> assumption

theorem jBaseWeight_prime_sq (p : ℕ) (hp : p.Prime) :
    jBaseWeight (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 1) := by
  apply BrunTitchmarsh.jBaseWeight_prime_sq <;> assumption

theorem jBaseWeight_prime_high (p k : ℕ) (hp : p.Prime) :
    jBaseWeight (p ^ (k + 3)) = 0 := by
  apply BrunTitchmarsh.jBaseWeight_prime_high <;> assumption

noncomputable alias reciprocalKernel := BrunTitchmarsh.reciprocalKernel
noncomputable alias jBaseDivWeight := BrunTitchmarsh.jBaseDivWeight
theorem jBaseDivWeight_convolution (n : ℕ) :
    (jBaseDivWeight * reciprocalKernel) n = jNumeratorKernel 1 n / (n : ℝ) := by
  apply BrunTitchmarsh.jBaseDivWeight_convolution <;> assumption

theorem sum_reciprocalKernel (N : ℕ) :
    (∑ n ∈ Icc 1 N, reciprocalKernel n) = (harmonic N : ℝ) := by
  apply BrunTitchmarsh.sum_reciprocalKernel <;> assumption

theorem jSum_one_harmonic_convolution (X : ℝ) :
    jSum 1 X = ∑ d ∈ Icc 1 ⌊X⌋₊,
      (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_one_harmonic_convolution <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
noncomputable alias threeQuarterDenom := BrunTitchmarsh.threeQuarterDenom
theorem threeQuarterDenom_zero : threeQuarterDenom 0 = 0 := by
  apply BrunTitchmarsh.threeQuarterDenom_zero <;> assumption

theorem threeQuarterDenom_one : threeQuarterDenom 1 = 1 := by
  apply BrunTitchmarsh.threeQuarterDenom_one <;> assumption

theorem threeQuarterDenom_nonneg (n : ℕ) : 0 ≤ threeQuarterDenom n := by
  apply BrunTitchmarsh.threeQuarterDenom_nonneg <;> assumption

theorem threeQuarterDenom_pos {n : ℕ} (hn : 0 < n) : 0 < threeQuarterDenom n := by
  apply BrunTitchmarsh.threeQuarterDenom_pos <;> assumption

theorem threeQuarterDenom_mul (m n : ℕ) :
    threeQuarterDenom (m * n) = threeQuarterDenom m * threeQuarterDenom n := by
  apply BrunTitchmarsh.threeQuarterDenom_mul <;> assumption

theorem threeQuarterDenom_sq (n : ℕ) :
    threeQuarterDenom (n ^ 2) = (n : ℝ) * Real.sqrt n := by
  apply BrunTitchmarsh.threeQuarterDenom_sq <;> assumption

theorem threeQuarterDenom_mul_root (n : ℕ) :
    threeQuarterDenom n * Real.sqrt (Real.sqrt n) = (n : ℝ) := by
  apply BrunTitchmarsh.threeQuarterDenom_mul_root <;> assumption

theorem fourthRoot_ge_one {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (Real.sqrt n) := by
  apply BrunTitchmarsh.fourthRoot_ge_one <;> assumption

theorem log_nat_le_four_root {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
  apply BrunTitchmarsh.log_nat_le_four_root <;> assumption

theorem one_add_log_div_le_threeQuarter {n : ℕ} (hn : 1 ≤ n) :
    (1 + Real.log n) / (n : ℝ) ≤ 5 / threeQuarterDenom n := by
  apply BrunTitchmarsh.one_add_log_div_le_threeQuarter <;> assumption

theorem one_div_le_threeQuarter {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ 1 / threeQuarterDenom n := by
  apply BrunTitchmarsh.one_div_le_threeQuarter <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem hasSum_of_three_terms {f : ℕ → ℝ} (hf : ∀ k, f (k + 3) = 0) :
    HasSum f (f 0 + f 1 + f 2) := by
  apply BrunTitchmarsh.hasSum_of_three_terms <;> assumption

theorem jBaseWeight_abs_hasSum_threeQuarter {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |jBaseWeight (p ^ k)| / threeQuarterDenom (p ^ k))
      (1 + 1 / (((p : ℝ) - 1) * threeQuarterDenom p) +
        1 / (((p : ℝ) - 1) * Real.sqrt p)) := by
  apply BrunTitchmarsh.jBaseWeight_abs_hasSum_threeQuarter <;> assumption

theorem jBaseWeight_local_threeQuarter_le {p : ℕ} (hp : p.Prime) :
    1 / (((p : ℝ) - 1) * threeQuarterDenom p) +
      1 / (((p : ℝ) - 1) * Real.sqrt p) ≤ 16 / ((p : ℝ) * Real.sqrt p) := by
  apply BrunTitchmarsh.jBaseWeight_local_threeQuarter_le <;> assumption

theorem jBaseWeight_threeQuarter_summable :
    Summable (fun n : ℕ => |jBaseWeight n| / threeQuarterDenom n) := by
  apply BrunTitchmarsh.jBaseWeight_threeQuarter_summable <;> assumption

theorem jBaseWeight_log_majorant_summable :
    Summable (fun n : ℕ => |jBaseWeight n| / (n : ℝ) * (1 + Real.log n)) := by
  apply BrunTitchmarsh.jBaseWeight_log_majorant_summable <;> assumption

theorem jBaseWeight_abs_div_summable : Summable (fun n : ℕ => |jBaseWeight n| / (n : ℝ)) := by
  apply BrunTitchmarsh.jBaseWeight_abs_div_summable <;> assumption

theorem jBaseWeight_div_summable : Summable (fun n : ℕ => jBaseWeight n / (n : ℝ)) := by
  apply BrunTitchmarsh.jBaseWeight_div_summable <;> assumption

theorem jBaseWeight_log_summable :
    Summable (fun n : ℕ => jBaseWeight n / (n : ℝ) * Real.log n) := by
  apply BrunTitchmarsh.jBaseWeight_log_summable <;> assumption

theorem jBaseWeight_hasSum_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseWeight (p ^ k) / (p ^ k : ℕ)) 1 := by
  apply BrunTitchmarsh.jBaseWeight_hasSum_div_prime <;> assumption

theorem jBaseWeight_sum_div : (∑' n : ℕ, jBaseWeight n / (n : ℝ)) = 1 := by
  apply BrunTitchmarsh.jBaseWeight_sum_div <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset Filter Topology
theorem harmonic_nonneg_real (N : ℕ) : (0 : ℝ) ≤ harmonic N := by
  apply BrunTitchmarsh.harmonic_nonneg_real <;> assumption

theorem harmonic_mono_real {M N : ℕ} (h : M ≤ N) : (harmonic M : ℝ) ≤ harmonic N := by
  apply BrunTitchmarsh.harmonic_mono_real <;> assumption

theorem harmonic_scaled_difference_bound {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |(harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ)| ≤ 1 + Real.log d := by
  apply BrunTitchmarsh.harmonic_scaled_difference_bound <;> assumption

theorem tendsto_harmonic_floor_sub_log :
    Tendsto (fun X : ℝ => (harmonic ⌊X⌋₊ : ℝ) - Real.log X)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  apply BrunTitchmarsh.tendsto_harmonic_floor_sub_log <;> assumption

theorem tendsto_harmonic_scaled_difference {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun X : ℝ => (harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))
      atTop (𝓝 (-Real.log d)) := by
  apply BrunTitchmarsh.tendsto_harmonic_scaled_difference <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset Filter Topology
theorem jBase_harmonic_summand_zero {X : ℝ} (hX : 0 ≤ X) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊X⌋₊) :
    (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) = 0 := by
  apply BrunTitchmarsh.jBase_harmonic_summand_zero <;> assumption

theorem jSum_one_harmonic_tsum {X : ℝ} (hX : 0 ≤ X) :
    jSum 1 X = ∑' d : ℕ, (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_one_harmonic_tsum <;> assumption

theorem jSum_one_sub_harmonic_tsum {X : ℝ} (hX : 0 ≤ X) :
    jSum 1 X - (harmonic ⌊X⌋₊ : ℝ) = ∑' d : ℕ, (jBaseWeight d / (d : ℝ)) *
      ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ)) := by
  apply BrunTitchmarsh.jSum_one_sub_harmonic_tsum <;> assumption

theorem jBase_scaled_harmonic_dominated {X : ℝ} (hX : 1 ≤ X) (d : ℕ) :
    ‖(jBaseWeight d / (d : ℝ)) * ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))‖ ≤
      |jBaseWeight d| / (d : ℝ) * (1 + Real.log d) := by
  apply BrunTitchmarsh.jBase_scaled_harmonic_dominated <;> assumption

theorem tendsto_jSum_one_sub_harmonic_moment :
    Tendsto (fun X : ℝ => jSum 1 X - (harmonic ⌊X⌋₊ : ℝ)) atTop
      (𝓝 (-(∑' d : ℕ, jBaseWeight d / (d : ℝ) * Real.log d))) := by
  apply BrunTitchmarsh.tendsto_jSum_one_sub_harmonic_moment <;> assumption

theorem tendsto_jSum_one_sub_harmonic_constant :
    Tendsto (fun X : ℝ => jSum 1 X - (harmonic ⌊X⌋₊ : ℝ)) atTop (𝓝 (jConstant 1)) := by
  apply BrunTitchmarsh.tendsto_jSum_one_sub_harmonic_constant <;> assumption

theorem jConstant_one_eq_log_moment :
    jConstant 1 = -(∑' d : ℕ, jBaseWeight d / (d : ℝ) * Real.log d) := by
  apply BrunTitchmarsh.jConstant_one_eq_log_moment <;> assumption

end Subcubic.Wheel210.BT
