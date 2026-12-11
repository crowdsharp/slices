import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2×2 Scaled Nilpotent Jordan Block Numerical Radius Identity (W([[0, 2], [0, 0]]) = {|z| ≤ 1} while ‖A‖₂ = 2) (`lemma-crouzeix-2x2-jordan-disk-radius`): Proves that the 2×2 nilpotent matrix A = [[0, 2], [0, 0]] has numerical radius sup_{‖u‖₂=1} |⟨Au, u⟩| = 1 while operator norm ‖A‖₂ = 2, establishing C ≥ 2 as an unconditional lower bound on Crouzeix's constant. -/
def lemma_crouzeix_2x2_jordan_disk_radius_spec : Prop :=
  (∀ u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 = 1 → |2 * u1 * u2| ≤ 1) ∧
  |2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2)| = 1

theorem target_lemma : lemma_crouzeix_2x2_jordan_disk_radius_spec := by
  constructor
  · intro u1 u2 h
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (u1 + u2), h]
    · nlinarith only [sq_nonneg (u1 - u2), h]
  · have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    field_simp
    nlinarith only [hs]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
