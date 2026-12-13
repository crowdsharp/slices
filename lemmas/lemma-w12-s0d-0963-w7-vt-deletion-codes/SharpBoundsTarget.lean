import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0963-w7-vt-deletion-codes`) feeding `summit-w7-vt-deletion-codes` (Varshamov–Tenengolts Deletion Code Sizes |VT₀(n)| Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (21/46, 25/46)) -/
def w12_s0d_0963_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((21 : ℝ) / (46 : ℝ)) * (u i) ^ 2 + ((25 : ℝ) / (46 : ℝ)) * (v i) ^ 2 -
      (((21 : ℝ) / (46 : ℝ)) * u i + ((25 : ℝ) / (46 : ℝ)) * v i) ^ 2)) =
      ((525 : ℝ) / (2116 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0963_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
