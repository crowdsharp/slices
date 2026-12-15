/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0063_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0063_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0063-polyak-lojasiewicz-linear-convergenc`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0063-polyak-lojasiewicz-linear-convergenc/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0063-polyak-lojasiewicz-linear-convergenc`) feeding `summit-polyak-lojasiewicz-linear-convergence` (Polyak–Łojasiewicz Non-Convex Linear Gradient-Descent Convergence Theorem):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 23/3) -/
def w12_s0d_0063_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((23 : ℝ) / (3 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((23 : ℝ) / (6 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0063_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
