/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-rudolph-abramov-rokhlin-entropy-ratio`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-rudolph-abramov-rokhlin-entropy-ratio/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
#  ×2 vs. ×3 Entropy Ratio for Invariant Measures (h_μ(×2^a) = a · h_μ(×2) > 0 Whenever a ≥ 1 and h_μ(×2) > 0)
CrowdSharp Stage 0 structural lemma `lemma-erg-rudolph-abramov-rokhlin-entropy-ratio` feeding `summit-furstenberg-times-2-times-3`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-rudolph-abramov-rokhlin-entropy-ratio`. -/
def lemma_statement : Prop :=
  ∀ a h : ℝ, 1 ≤ a → 0 < h → 0 < a * h ∧ h ≤ a * h

theorem target_lemma : lemma_statement := by
  intro a h ha hh
  have hprod := mul_le_mul_of_nonneg_right ha hh.le
  rw [one_mul] at hprod
  exact ⟨hh.trans_le hprod, hprod⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
