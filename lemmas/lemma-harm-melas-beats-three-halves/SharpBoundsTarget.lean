import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


/-!
# Melas 1D Centered Maximal Constant Strictly Exceeds 3/2: (12 · (3/2) − 11)² = 49 < 61
CrowdSharp Structural Lemma `lemma-harm-melas-beats-three-halves` (Harmonic Analysis & Kakeya — `summit-harmonic-fourier-kernels`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-melas-beats-three-halves`. -/
def harm_melas_beats_three_halves : Prop :=
  (12 * ((3 : ℝ) / 2) - 11) ^ 2 = 49 ∧ (49 : ℝ) < 61 ∧ (61 : ℝ) < (12 * (156753 / 100000) - 11) ^ 2

theorem target_lemma : harm_melas_beats_three_halves := by
  norm_num [harm_melas_beats_three_halves]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
