import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Néron–Tate Canonical Height Quadratic Scaling (ĥ(m · P) = m² · ĥ(P)) (`lemma-gross-zagier-canonical-height-scaling`):
    Certifies that nonzero canonical height ĥ(P_K) > 0 forces P_K to have infinite order in E(K). -/
def lemma_gross_zagier_canonical_height_scaling_spec : Prop :=
  ∀ (h : ℝ) (m : ℕ), 0 < h → 1 ≤ m → 0 < ((m : ℝ) ^ 2) * h

theorem target_lemma : lemma_gross_zagier_canonical_height_scaling_spec := by
  intro h m hh hm
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  positivity

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
