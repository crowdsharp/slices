import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0348-w9-sphere-packing-rate-gap`) feeding `summit-w9-sphere-packing-rate-gap` (Asymptotic Hamming Sphere-Packing Rate Ceiling 1 - H₂(δ/2) Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (21, 10)) -/
def w10_s0b_0348_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((21 : ℝ) * u i - (10 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((21 : ℝ) * u i + (10 : ℝ) * v i) * |(21 : ℝ) * u i - (10 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0348_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  set a := (21 : ℝ)*u i
  set b := (10 : ℝ)*v i
  have ha : 0 ≤ a := by dsimp [a]; linarith only [(h i).1]
  have hb : 0 ≤ b := by dsimp [b]; linarith only [(h i).2]
  have hab : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    (a-b)^2 = |a - b| * |a - b| := by rw [← pow_two,sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
