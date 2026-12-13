/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-bourgain-cube-const-to-ball-benchmark (bourgain-slicing-cube-isotropic-const -> bourgain-slicing-ball-floor)
   Formula:  BourgainCubeConst(u) → BourgainBallBenchmark(u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge linking L_{Q_n}^2 = 1/12 to the Euclidean ball benchmark. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (1 : ℝ) / 12 ≤ u → (1 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ u

theorem target_bridge : target_bound := by
  intro u hu
  apply le_trans _ hu
  have hden : (12 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    calc
      (12 : ℝ) = 2 * 3 * 2 := by norm_num
      _ ≤ 2 * Real.pi * Real.exp 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by norm_num))
          Real.exp_one_gt_two.le (by norm_num) (by positivity)
  exact one_div_le_one_div_of_le (by norm_num) hden

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
