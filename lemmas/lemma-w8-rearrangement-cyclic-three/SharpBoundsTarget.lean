import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_rearrangement_cyclic_three_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_rearrangement_cyclic_three_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-rearrangement-cyclic-three`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-rearrangement-cyclic-three/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Three-Term Cyclic Rearrangement Bound (a₁b₂ + a₂b₃ + a₃b₁ ≤ a₁b₁ + a₂b₂ + a₃b₃) (`lemma-w8-rearrangement-cyclic-three`):
    Certifies the n = 3 cyclic permutation case of the rearrangement inequality. -/
def lemma_w8_rearrangement_cyclic_three_spec : Prop :=
  ∀ (a1 a2 a3 b1 b2 b3 : ℝ), a1 ≤ a2 → a2 ≤ a3 → b1 ≤ b2 → b2 ≤ b3 →
    a1 * b2 + a2 * b3 + a3 * b1 ≤ a1 * b1 + a2 * b2 + a3 * b3

theorem target_lemma : lemma_w8_rearrangement_cyclic_three_spec := by
  intro a1 a2 a3 b1 b2 b3 ha12 ha23 hb12 hb23
  have h1 := mul_nonneg (sub_nonneg.mpr ha12) (sub_nonneg.mpr hb12)
  have h2 := mul_nonneg (sub_nonneg.mpr ha23) (sub_nonneg.mpr (hb12.trans hb23))
  nlinarith only [h1,h2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
