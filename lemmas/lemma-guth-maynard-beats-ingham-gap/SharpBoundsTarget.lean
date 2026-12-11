import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Exact Zero-Density Improvement Margin: 12/5 − 30/13 = 6/65 > 0 (`lemma-guth-maynard-beats-ingham-gap`):
    Certifies the exact rational improvement 6/65 of Guth–Maynard (30/13) over Ingham's 1940 constant (12/5). -/
def lemma_guth_maynard_beats_ingham_gap_spec : Prop :=
  (12 : ℝ) / 5 - (30 : ℝ) / 13 = (6 : ℝ) / 65 ∧ (0 : ℝ) < (6 : ℝ) / 65

theorem target_lemma : lemma_guth_maynard_beats_ingham_gap_spec := by
  norm_num [lemma_guth_maynard_beats_ingham_gap_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
