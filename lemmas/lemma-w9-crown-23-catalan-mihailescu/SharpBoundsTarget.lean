/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_crown_23_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_crown_23_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-crown-23-catalan-mihailescu`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-crown-23-catalan-mihailescu/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-23-catalan-mihailescu`) feeding `summit-catalan-mihailescu` (Catalan's Conjecture (Mihăilescu's Theorem) in Lean 4):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 11, Offset m = 11) -/
def w9_crown_23_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((11 : ℝ) * w i + (11 : ℝ))) * (∑ i : Fin n, ((11 : ℝ) * w i + (11 : ℝ)))

theorem target_lemma : w9_crown_23_spec := by
  intro n w lam hw
  have hpos (i : Fin n) : 0 < (11 : ℝ) * w i + 11 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i _
    exact div_nonneg (sq_nonneg _) (hpos i).le
  · intro i _
    exact (hpos i).le
  · intro i _
    rw [div_mul_cancel₀ _ (hpos i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
