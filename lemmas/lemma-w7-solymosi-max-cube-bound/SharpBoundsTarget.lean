import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Product Bound N⁴ ≤ S² P Implies max(S, P)³ ≥ N⁴ (`lemma-w7-solymosi-max-cube-bound`):
    Certifies the algebraic extraction of the 4/3 sum-product exponent from Solymosi's energy-sumset inequality. -/
def lemma_w7_solymosi_max_cube_bound_spec : Prop :=
  ∀ (N S P : ℝ), 0 ≤ S → 0 ≤ P → N ^ 4 ≤ S ^ 2 * P → N ^ 4 ≤ (max S P) ^ 3

theorem target_lemma : lemma_w7_solymosi_max_cube_bound_spec := by
  intro N S P hS hP h
  have hh := pow_le_pow_left₀ hS (le_max_left S P) 2
  calc
    _ ≤ S ^ 2 * P := h
    _ ≤ (max S P) ^ 2 * max S P :=
      mul_le_mul hh (le_max_right S P) hP (sq_nonneg _)
    _ = _ := by ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
