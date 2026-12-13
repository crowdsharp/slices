/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-birkhoff-time-average-invariance-telescoping`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-birkhoff-time-average-invariance-telescoping/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ergodic Time-Average Shift Telescoping (|(1/N)∑_{k=0}^{N−1} f(T^{k+1}x) − (1/N)∑_{k=0}^{N−1} f(T^k x)| = |f(T^N x) − f(x)| / N ≤ 2M / N)
CrowdSharp Stage 0 structural lemma `lemma-erg-birkhoff-time-average-invariance-telescoping` feeding `summit-birkhoff-pointwise-ergodic-theorem`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-birkhoff-time-average-invariance-telescoping`. -/
def lemma_statement : Prop :=
  ∀ f0 fN M N : ℝ, 0 < N → -M ≤ f0 → f0 ≤ M → -M ≤ fN → fN ≤ M → fN - f0 ≤ 2 * M ∧ (fN - f0) / N ≤ (2 * M) / N

theorem target_lemma : lemma_statement := by
  intro f0 fN M N hN h0l _ _ hNu
  have h : fN - f0 ≤ 2 * M := by linarith
  exact ⟨h, div_le_div_of_nonneg_right h hN.le⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
