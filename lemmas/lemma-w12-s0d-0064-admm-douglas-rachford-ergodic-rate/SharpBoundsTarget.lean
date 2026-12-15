/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0064_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0064_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0064-admm-douglas-rachford-ergodic-rate`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0064-admm-douglas-rachford-ergodic-rate/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0064-admm-douglas-rachford-ergodic-rate`) feeding `summit-admm-douglas-rachford-ergodic-rate` (Moreau Proximal Firm Nonexpansiveness & Krasnosel'skii–Mann O(1/T) Fixed-Point Residual Theorem):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 24/3) -/
def w12_s0d_0064_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((24 : ℝ) / (3 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((24 : ℝ) / (6 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0064_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
