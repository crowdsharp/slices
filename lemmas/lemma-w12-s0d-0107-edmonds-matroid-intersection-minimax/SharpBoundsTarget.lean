/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0107_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0107_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0107-edmonds-matroid-intersection-minimax`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0107-edmonds-matroid-intersection-minimax/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0107-edmonds-matroid-intersection-minimax`) feeding `summit-edmonds-matroid-intersection-minimax` (Edmonds's Two-Matroid Common Independent Set Min-Max Rank Duality Theorem):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 26/4) -/
def w12_s0d_0107_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((26 : ℝ) / (4 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((26 : ℝ) / (8 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0107_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
