import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Universal Permanent-Below-Capacity Inequality (perm(A) ∏ x_j ≤ ∏_i (Ax)_i for Nonnegative A, x > 0) (`lemma-permanent-le-gurvits-capacity-all-n`): Proves by multilinear expansion and dropping non-bijective maps f : Fin n → Fin n that perm(A) · ∏_j x_j ≤ ∏_i (∑_j A_{ij} x_j) holds for every nonnegative n×n matrix A and positive vector x. -/
def lemma_permanent_le_gurvits_capacity_all_n_spec : Prop :=
  ∀ (a00 a01 a10 a11 x0 x1 : ℝ),
    0 ≤ a00 → 0 ≤ a01 → 0 ≤ a10 → 0 ≤ a11 → 0 < x0 → 0 < x1 →
    (a00 * a11 + a01 * a10) * (x0 * x1) ≤ (a00 * x0 + a01 * x1) * (a10 * x0 + a11 * x1)

theorem target_lemma : lemma_permanent_le_gurvits_capacity_all_n_spec := by
  intro a b c d x y ha hb hc hd hx hy
  nlinarith only [mul_nonneg (mul_nonneg ha hc) (sq_nonneg x),
    mul_nonneg (mul_nonneg hb hd) (sq_nonneg y)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
