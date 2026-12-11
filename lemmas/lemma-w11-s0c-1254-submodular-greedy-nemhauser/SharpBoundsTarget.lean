/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1254_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1254_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1254-submodular-greedy-nemhauser`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1254-submodular-greedy-nemhauser/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1254-submodular-greedy-nemhauser`) feeding `summit-submodular-greedy-nemhauser` (Nemhauser–Wolsey–Fisher (1 − 1/e) Monotone Submodular Greedy Theorem):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 8, Coupling 2) -/
def w11_s0c_1254_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (8 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((4 : ℝ) / (32 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_s0c_1254_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i hi
  nlinarith only [sq_nonneg ((8 : ℝ) * u i + v i)]

#print axioms target_lemma

end CrowdSharp.Lemmas
