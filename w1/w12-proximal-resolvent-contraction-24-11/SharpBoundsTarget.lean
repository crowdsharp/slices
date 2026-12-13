import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-proximal-resolvent-contraction-24-11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-proximal-resolvent-contraction-24-11` — Monotone Operators · Proximal-Point Resolvent Theory):
    Rockafellar Proximal-Point Resolvent Squared Contraction Constant at Gain γμ = 24/11.
    R. T. Rockafellar's (1976) exact squared resolvent contraction factor 1/(1+γμ)² = 121/1225 at step gain γμ = 24/11, strictly improving the linear firm-nonexpansiveness bound 1/(1+2γμ) = 11/59. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((24 : ℝ) / (11 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ C * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

theorem target_bound : target_pred (121/1225) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v gu gv h
  have hs : (-455/121 : ℝ) * (∑ i : Fin d, (u i-v i)^2) +
    (70/11 : ℝ) * (∑ i : Fin d, (gu i-gv i)*(u i-v i)) ≤
    ∑ i : Fin d, ((u i+gu i)-(v i+gv i))^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg ((gu i-gv i)-(24/11:ℝ)*(u i-v i))]
  nlinarith only [hs,h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
