import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-polyak-gradient-contraction-11-24/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-polyak-gradient-contraction-11-24` — Optimization · Smooth Strongly Convex Rates):
    Polyak–Nesterov Optimal Gradient-Step Squared Contraction Factor for (μ=11, L=24).
    Exact dimension-free squared contraction factor ((L−μ)/(L+μ))² = 169/1225 at optimal step η* = 2/(μ+L) = 2/35 for (11, 24)-smooth strongly convex gradients, strictly improving the short-step η = 1/L rate (1 − μ/L)² = 169/576. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v : Fin d → ℝ),
    (264 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (35 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (35 : ℝ)) * v i) ^ 2) ≤ C * (∑ i : Fin d, (u i) ^ 2)

theorem target_bound : target_pred (169/1225) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v h
  have hs : (∑ i : Fin d, (u i - (2/35 : ℝ) * v i)^2) =
      (∑ i : Fin d, (u i)^2) - (4/35 : ℝ) * (∑ i : Fin d, u i * v i) +
        (4/1225 : ℝ) * (∑ i : Fin d, (v i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  nlinarith only [h,hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
