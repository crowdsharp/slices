import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination


/-!
# Nonnegativity of the Motzkin Polynomial (Non-SOS Benchmark)
CrowdSharp Structural Lemma `lemma-pnp-motzkin-poly-nonneg-amgm` (P vs. NP Buildup — `summit-sos-hilbert17-motzkin-planted-clique`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-motzkin-poly-nonneg-amgm`. -/
def pnp_motzkin_poly_nonneg_amgm : Prop :=
  ∀ x y : ℝ, x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * x ^ 2 * y ^ 2 ≥ 0

theorem target_lemma : pnp_motzkin_poly_nonneg_amgm := by
  intro x y
  let a := |x*y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2 = x^2*y^2 := by
    dsimp [a]
    rw [sq_abs, mul_pow]
  have hxy : 2*a ≤ x^2+y^2 := by
    dsimp [a]
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hmul := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg a)
  have hfac : 0 ≤ (a-1)^2*(2*a+1) := mul_nonneg (sq_nonneg _) (by linarith)
  calc
    _ = (x^2+y^2-2*a)*a^2 + (a-1)^2*(2*a+1) := by
      linear_combination -(x^2+y^2-3)*ha2
    _ ≥ 0 := add_nonneg hmul hfac

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
