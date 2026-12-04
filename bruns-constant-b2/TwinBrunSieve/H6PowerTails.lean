import TwinBrunSieve.PowerTailCalculus
import TwinBrunSieve.KernelConvergence

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

noncomputable def h6PowerMajorant (c x : ℝ) : ℝ :=
  8*x^(-(8/5 : ℝ))+c*x^(-(6/5 : ℝ))+4*x^(-(9/5 : ℝ))

noncomputable def h6TerminalBound (c x : ℝ) : ℝ :=
  (40/3)*x^(-(3/5 : ℝ))+(5*c)*x^(-(1/5 : ℝ))+5*x^(-(4/5 : ℝ))

theorem h6PowerMajorant_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ h6PowerMajorant c x := by
  unfold h6PowerMajorant
  positivity

theorem h6PowerMajorant_summable (c : ℝ) :
    Summable (fun n : ℕ => h6PowerMajorant c n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ)^(-(8/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => (n : ℝ)^(-(6/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h3 : Summable (fun n : ℕ => (n : ℝ)^(-(9/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact ((h1.mul_left 8).add (h2.mul_left c)).add (h3.mul_left 4)

/-- The slowest contribution is x^(-1/5), not x^(-3/5). -/
theorem h6PowerMajorant_tail_bound {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, natTailAfter (fun n => h6PowerMajorant c n) N n) ≤
      h6TerminalBound c N := by
  have h1 : Summable (fun n : ℕ => (n : ℝ)^(-(8/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => (n : ℝ)^(-(6/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h3 : Summable (fun n : ℕ => (n : ℝ)^(-(9/5 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hb1 := powerTailAfter_bound (r:=-(8/5 : ℝ)) (by norm_num) hN
  have hb2 := powerTailAfter_bound (r:=-(6/5 : ℝ)) (by norm_num) hN
  have hb3 := powerTailAfter_bound (r:=-(9/5 : ℝ)) (by norm_num) hN
  unfold h6PowerMajorant
  rw [natTailAfter_tsum_add ((h1.mul_left 8).add (h2.mul_left c)) (h3.mul_left 4),
    natTailAfter_tsum_add (h1.mul_left 8) (h2.mul_left c),
    natTailAfter_tsum_mul_left, natTailAfter_tsum_mul_left, natTailAfter_tsum_mul_left]
  have h := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 8))
      (mul_le_mul_of_nonneg_left hb2 hc))
    (mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℝ) ≤ 4))
  convert h using 1 <;> norm_num [powerTailPrimitive,h6TerminalBound] <;> ring

theorem kernelPrimeMajorant_two_fifths (n : ℕ) :
    kernelPrimeMajorant (2/5) n = h6PowerMajorant 6 n := by
  norm_num [kernelPrimeMajorant,h6PowerMajorant]

end TwinBrunSieve
