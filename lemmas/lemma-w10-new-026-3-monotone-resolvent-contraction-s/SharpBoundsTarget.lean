import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-026-3-monotone-resolvent-contraction-s`) feeding `summit-w10-monotone-resolvent-contraction-step-6` (Minty–Rockafellar All-Dimension Strongly Monotone Resolvent Contraction Theorem (γμ = 6)):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 21/17) -/
def w10_new_026_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((21 : ℝ) / (17 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((21 : ℝ) / (17 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((42 : ℝ) / (17 : ℝ)) * (∑ i : Fin d, u i * v i)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_026_3_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
