import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Cubic Factorization Identity: x³ + y³ + z³ - 3xyz = (1/2)(x+y+z)((x-y)²+(y-z)²+(z-x)²) -/
noncomputable def lemma_cubic_factor_3xyz_spec : Prop :=
  ∀ x y z : ℝ, x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
    (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2)

theorem target_lemma : lemma_cubic_factor_3xyz_spec := by
  intro x y z
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
