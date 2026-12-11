import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Berlekamp–Welch Error-Locator Existence Lemma (E* = ∏_{i ∈ Err} (X − x_i) Satisfies (P · E*)(x_i) = y_i E*(x_i)) (`lemma-berlekamp-welch-existence-locator`): Whenever y_i = P(x_i) both sides match, and whenever i ∈ Err the factor (X − x_i) in E* makes E*(x_i) = 0 so both sides vanish! -/
def lemma_berlekamp_welch_existence_locator_spec : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ) (P : Polynomial ℝ),
    let Err := Finset.univ.filter (fun i : Fin n => y i ≠ P.eval (x i))
    let Estar : Polynomial ℝ := ∏ j ∈ Err, (Polynomial.X - Polynomial.C (x j))
    Estar ≠ 0 ∧ Estar.natDegree ≤ Err.card ∧
    (∀ i : Fin n, (P * Estar).eval (x i) = (y i) * (Estar.eval (x i)))

theorem target_lemma : lemma_berlekamp_welch_existence_locator_spec := by
  classical
  intro n x y P
  dsimp only
  let S := Finset.univ.filter (fun i => y i ≠ P.eval (x i))
  change _ ≠ 0 ∧ _ ≤ S.card ∧ _
  refine ⟨(Polynomial.monic_prod_X_sub_C x S).ne_zero, ?_, ?_⟩
  · simp [S]
  · intro i
    rw [Polynomial.eval_mul]
    by_cases h : y i = P.eval (x i)
    · rw [h]
    · have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hz : (∏ j ∈ S, (Polynomial.X - Polynomial.C (x j))).eval (x i) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hi (by simp)
      change _ * (∏ j ∈ S, (Polynomial.X - Polynomial.C (x j))).eval (x i) = _ * _
      rw [hz, mul_zero, mul_zero]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
