import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_steepest_descent_kantorovich_contraction_spec : Prop :=
  ∀ m M : ℝ, m + M ≠ 0 →
    1 - (4 * m * M) / ((M + m) ^ 2) = ((M - m) / (M + m)) ^ 2
theorem target_lemma : lemma_steepest_descent_kantorovich_contraction_spec := by
  intro m M h
  have h' : M + m ≠ 0 := by simpa [add_comm] using h
  field_simp
  <;> ring
#print axioms target_lemma
end CrowdSharp.Lemmas
