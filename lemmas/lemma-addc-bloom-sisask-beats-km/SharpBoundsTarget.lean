import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Bloom–Sisask (1/9) Strictly Beats Kelley–Meka (1/12) Below Behrend (1/2)
CrowdSharp Structural Lemma `lemma-addc-bloom-sisask-beats-km` (Additive Combinatorics — `summit-szemeredi-pfr-kelley-meka-lss`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-bloom-sisask-beats-km`. -/
def addc_bloom_sisask_beats_km : Prop :=
  ((1 : ℝ) / 12 < (1 : ℝ) / 9) ∧ ((1 : ℝ) / 9 < (1 : ℝ) / 2)

theorem target_lemma : addc_bloom_sisask_beats_km := by
  norm_num [addc_bloom_sisask_beats_km]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
