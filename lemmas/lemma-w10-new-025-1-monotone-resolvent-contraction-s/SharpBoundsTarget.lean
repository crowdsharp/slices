import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_025_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_025_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-025-1-monotone-resolvent-contraction-s`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-025-1-monotone-resolvent-contraction-s/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-025-1-monotone-resolvent-contraction-s`) feeding `summit-w10-monotone-resolvent-contraction-step-5` (Minty–Rockafellar All-Dimension Strongly Monotone Resolvent Contraction Theorem (γμ = 5)):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 16/17) -/
def w10_new_025_1_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((16 : ℝ) / (17 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((16 : ℝ) / (17 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((32 : ℝ) / (17 : ℝ)) * (∑ i : Fin d, u i * v i)

theorem target_lemma : w10_new_025_1_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
