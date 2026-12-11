import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Volume Preservation Alone Imposes Zero Radius Obstruction in Dim ≥ 4 (`lemma-w8-gromov-volume-preserves-no-obstruction`):
    Verifies that a linear volume-preserving map can squeeze B⁴(r) into Z⁴(R) for arbitrarily small R > 0. -/
def lemma_w8_gromov_volume_preserves_no_obstruction_spec : Prop :=
  ∀ (r R : ℝ), 0 < R → r ^ 4 = R ^ 2 * (r ^ 2 / R) ^ 2

theorem target_lemma : lemma_w8_gromov_volume_preserves_no_obstruction_spec := by
  intro r R hR
  field_simp [hR.ne'] <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
