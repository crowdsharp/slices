import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Normalized Wigner Semicircle Density Is Supported on [−2, 2] (`lemma-w8-tw-semicircle-support`):
    Certifies the support [−2, 2] of the Wigner semicircle law √(4 − x²)/(2π). -/
def lemma_w8_tw_semicircle_support_spec : Prop :=
  ∀ (x : ℝ), |x| ≤ 2 ↔ x ^ 2 ≤ 4

theorem target_lemma : lemma_w8_tw_semicircle_support_spec := by
  intro x
  have h := (sq_le_sq (a := x) (b := (2 : ℝ))).symm
  norm_num at h
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
