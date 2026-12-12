import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.dioph_markov_discrete_spectrum_below_3 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : dioph_markov_discrete_spectrum_below_3 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-dioph-markov-discrete-spectrum-below-3`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-dioph-markov-discrete-spectrum-below-3/ (exclude .lake/) -/



/-!
# Markov Discrete Spectrum Formula √(9 − 4/m²) < 3 for All Markov Numbers m ∈ {1, 2, 5, 13}: 5 < 8 < 221/25 < 1517/169 < 9
CrowdSharp Structural Lemma `lemma-dioph-markov-discrete-spectrum-below-3` (Diophantine & Transcendence — `summit-hurwitz-markov-spectrum`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-markov-discrete-spectrum-below-3`. -/
def dioph_markov_discrete_spectrum_below_3 : Prop :=
  (9 : ℝ) - 4 / (1 ^ 2) = 5 ∧
  (9 : ℝ) - 4 / (2 ^ 2) = 8 ∧
  (9 : ℝ) - 4 / (5 ^ 2) = 221 / 25 ∧
  (9 : ℝ) - 4 / (13 ^ 2) = 1517 / 169 ∧
  (5 : ℝ) < 8 ∧ (8 : ℝ) < 221 / 25 ∧ (221 : ℝ) / 25 < 1517 / 169 ∧ (1517 : ℝ) / 169 < 9

theorem target_lemma : dioph_markov_discrete_spectrum_below_3 := by
  unfold dioph_markov_discrete_spectrum_below_3
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
