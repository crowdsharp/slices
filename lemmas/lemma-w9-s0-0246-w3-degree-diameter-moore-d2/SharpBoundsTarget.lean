/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0246_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0246_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0246-w3-degree-diameter-moore-d2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0246-w3-degree-diameter-moore-d2/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0246-w3-degree-diameter-moore-d2`) feeding `summit-w3-degree-diameter-moore-d2` (Degree-Diameter Problem (Diameter 2 & 3 Moore Bounds) Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 25, Multiplier m = 8) -/
def w9_s0_0246_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((25 : ℝ) * d i + (8 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((25 : ℝ) * d i + (8 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0246_spec := by
  intro n d
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => 25 * d i + 8)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
