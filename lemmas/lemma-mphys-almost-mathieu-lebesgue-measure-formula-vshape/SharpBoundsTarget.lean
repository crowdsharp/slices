import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Last–Avila–Krikorian Almost-Mathieu Spectral Measure Formula |Σ_λ| = 4|1 − |λ|| (Equals 4 at Free Laplacian λ = 0, Vanishes Uniquely at Critical λ = ±1!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-almost-mathieu-lebesgue-measure-formula-vshape` feeding `summit-w8-avila-ten-martini-cantor`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-almost-mathieu-lebesgue-measure-formula-vshape`. -/
def lemma_statement : Prop :=
  ((4 * |1 - (0 : ℝ)| = 4)) ∧ (∀ lam : ℝ, 0 ≤ lam → (4 * |1 - lam| = 0 ↔ lam = 1))

theorem target_lemma : lemma_statement := by
  constructor
  · norm_num
  · intro lam _
    rw [mul_eq_zero,or_iff_right (by norm_num : (4 : ℝ) ≠ 0),abs_eq_zero,sub_eq_zero]
    exact eq_comm

end SharpBounds

#print axioms SharpBounds.target_lemma
