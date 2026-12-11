/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1076_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1076_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1076-expander-mixing-cheeger`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1076-expander-mixing-cheeger/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1076-expander-mixing-cheeger`) feeding `summit-expander-mixing-cheeger` (Sharp Expander Mixing Lemma for (n, d, λ)-Regular Graphs):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 4, Multiplier m = 12) -/
def w9_s0_1076_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((4 : ℝ) * d i + (12 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((4 : ℝ) * d i + (12 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1076_spec := by
  intro n d
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => 4 * d i + 12)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
