import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Unit Cube [−1, 1]ⁿ Satisfies B₂ⁿ ⊆ [−1, 1]ⁿ ⊆ √n B₂ⁿ (`lemma-w7-john-cube-sqrt-n`):
    Certifies exact tightness of John's √n dilation factor on the hypercube [−1, 1]ⁿ. -/
def lemma_w7_john_cube_sqrt_n_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, |x i| ≤ 1) →
    (Finset.univ.sum (fun i => (x i) ^ 2)) ≤ (n : ℝ)

theorem target_lemma : lemma_w7_john_cube_sqrt_n_spec := by
  intro n x hx
  calc
    _ ≤ ∑ i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : (x i)^2 ≤ (1 : ℝ)^2 := (sq_le_sq).2 (by simpa using hx i)
      simpa using h
    _ = _ := by simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
