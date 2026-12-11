/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_schur_ordered_factorization_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_schur_ordered_factorization_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-schur-ordered-factorization`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-schur-ordered-factorization/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Ordered Schur Factorization (a ≥ b ≥ c ≥ 0 ⟹ Schur Form ≥ 0) (`lemma-w6-schur-ordered-factorization`):
    Proves the exact ordered factorization establishing Schur's degree-3 inequality without SOS. -/
def lemma_w6_schur_ordered_factorization_spec : Prop :=
  ∀ (a b c : ℝ), 0 ≤ c → c ≤ b → b ≤ a →
    0 ≤ (a - b) * (a * (a - c) - b * (b - c)) + c * (a - c) * (b - c)

private theorem ordered_schur (a b c : ℝ) (hc : 0≤c) (hcb : c≤b) (hba : b≤a) :
    0 ≤ (a-b)*(a*(a-c)-b*(b-c)) + c*(a-c)*(b-c) := by
  have hca := hcb.trans hba
  have h : a*(a-c)-b*(b-c) = (a-b)*(a+b-c) := by ring
  rw [h]
  have hsum : 0 ≤ a+b-c := by linarith only [hc,hcb,hba]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba) (mul_nonneg (sub_nonneg.mpr hba) hsum))
    (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hca)) (sub_nonneg.mpr hcb))

theorem target_lemma : lemma_w6_schur_ordered_factorization_spec  := by
  exact ordered_schur

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
