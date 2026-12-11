/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0206_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0206_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0206-mays-theorem-majority-rule-uniquenes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0206-mays-theorem-majority-rule-uniquenes/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0206-mays-theorem-majority-rule-uniquenes`) feeding `summit-mays-theorem-majority-rule-uniqueness` (May's Theorem: Axiomatic Characterization of Two-Alternative Simple Majority Rule):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 2/7) -/
def w12_s0d_0206_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((2 : ℝ) / (7 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((2 : ℝ) / (14 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0206_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_add, mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
