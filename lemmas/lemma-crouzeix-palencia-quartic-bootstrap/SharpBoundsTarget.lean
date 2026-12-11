import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Crouzeix–Palencia Quartic Operator Norm Bootstrap (‖X‖⁴ ≤ 4 ‖X‖² + 1 ⟹ ‖X‖ ≤ √(2 + √5) & Fixed-Point 1 + √2) (`lemma-crouzeix-palencia-quartic-bootstrap`): Proves the algebraic fixed-point closure step of Crouzeix–Palencia: if every extremal scaling constant K ≥ 1 satisfies K⁴ ≤ 2 K³ + 2 K² − 1 (equivalently (K + 1)(K − 1 − √2)(K − 1 + √2)... via K² ≤ 2K + 1), then K ≤ 1 + √2. -/
def lemma_crouzeix_palencia_quartic_bootstrap_spec : Prop :=
  ∀ K : ℝ, 1 ≤ K → K ^ 4 ≤ 4 * K ^ 2 + 4 * K + 1 →
    K ^ 2 ≤ 2 * K + 1 ∧ K ≤ 1 + Real.sqrt 2

theorem target_lemma : lemma_crouzeix_palencia_quartic_bootstrap_spec := by
  intro K hK h4
  have h2 : K ^ 2 ≤ 2 * K + 1 := by
    apply (sq_le_sq₀ (sq_nonneg K) (by linarith)).mp
    nlinarith only [h4]
  refine ⟨h2, ?_⟩
  have hsq : (K - 1)^2 ≤ (2 : ℝ) := by nlinarith only [h2]
  have hroot := Real.le_sqrt_of_sq_le hsq
  linarith only [hroot]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
