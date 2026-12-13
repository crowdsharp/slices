import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0512-w8-titu-engels-cauchy-lemma`) feeding `summit-w8-titu-engels-cauchy-lemma` (Titu's Lemma (Engel Form of Cauchy–Schwarz: ∑ a_i²/b_i ≥ (∑ a_i)² / ∑ b_i)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (21, 14)) -/
def w12_s0d_0512_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((21 : ℝ) * u i + (14 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((21 : ℝ) * u i - (14 : ℝ) * v i) ^ 2) =
      (882 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (392 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0512_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
