import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum


/-!
# Effective Cubic Progress: 2 < 2.45 < 3 (Roth Ineffective 2 < Bennett 1997 Effective ∛2 Exponent 2.45 < Liouville 3)
CrowdSharp Structural Lemma `lemma-dioph-bennett-effective-cbrt2-beats-liouville` (Diophantine & Transcendence — `summit-roth-diophantine-approximation`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-bennett-effective-cbrt2-beats-liouville`. -/
def dioph_bennett_effective_cbrt2_beats_liouville : Prop :=
  (2 : ℝ) < 49 / 20 ∧ (49 : ℝ) / 20 < 3

theorem target_lemma : dioph_bennett_effective_cbrt2_beats_liouville := by
  norm_num [dioph_bennett_effective_cbrt2_beats_liouville]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
