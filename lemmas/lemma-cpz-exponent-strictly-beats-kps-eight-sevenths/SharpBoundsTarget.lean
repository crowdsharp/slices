import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cohen–Pohoata–Zakharov Exponent Dominance Lemma (8/7 < 16007/14000 < 2) (`lemma-cpz-exponent-strictly-beats-kps-eight-sevenths`): Certifies the rational arithmetic separation 8/7 < 8/7 + 1/2000 = 16007/14000 < 2 between Komlós–Pintz–Szemerédi (1981), Cohen–Pohoata–Zakharov (2024), and the KPS quadratic ceiling 2. -/
def lemma_cpz_exponent_strictly_beats_kps_eight_sevenths_spec : Prop :=
  (8 : ℝ) / 7 < (16007 : ℝ) / 14000 ∧ (16007 : ℝ) / 14000 < 2

theorem target_lemma : lemma_cpz_exponent_strictly_beats_kps_eight_sevenths_spec := by
  norm_num [lemma_cpz_exponent_strictly_beats_kps_eight_sevenths_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
