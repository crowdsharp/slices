import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-polyak-gradient-contraction-1-10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-polyak-gradient-contraction-1-10` — Optimization · Smooth Strongly Convex Rates):
    Polyak–Nesterov Optimal Gradient-Step Squared Contraction Factor for (μ=1, L=10).
    Exact dimension-free squared contraction factor ((L−μ)/(L+μ))² = 81/121 at optimal step η* = 2/(μ+L) = 2/11 for (1, 10)-smooth strongly convex gradients, strictly improving the short-step η = 1/L rate (1 − μ/L)² = 81/100. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v : Fin d → ℝ),
    (10 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (11 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (11 : ℝ)) * v i) ^ 2) ≤ C * (∑ i : Fin d, (u i) ^ 2)

theorem target_bound : target_pred (81/121) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v h
  have hexpand : (∑ i : Fin d, (u i - (2/11 : ℝ) * v i)^2) =
      (∑ i : Fin d, (u i)^2) - (4/11 : ℝ) * (∑ i : Fin d, u i*v i) +
      (4/121 : ℝ) * (∑ i : Fin d, (v i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  show (∑ i : Fin d, (u i - (2/11 : ℝ) * v i)^2) ≤ _
  rw [hexpand]
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
