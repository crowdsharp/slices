import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-feshbach-schrieffer-wolff-shift-m12-n1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-feshbach-schrieffer-wolff-shift-m12-n1` — Mathematical Physics · Feshbach–Schrieffer–Wolff Block Hamiltonians):
    Non-Perturbative Feshbach–Schrieffer–Wolff Quantum Ground-State Shift at Coupling g = 12/143.
    Exact non-perturbative Feshbach–Schrieffer–Wolff ground-state energy downward shift (√(1+4g²) − 1)/2 = 1/143 = 1/143 for unit spectral gap Δ = 1 and coupling ‖V‖ ≤ g = 12/143, strictly sharpening second-order Rayleigh–Schrödinger perturbation theory g²/Δ = 144/20449. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d₁ d₂ : ℕ) (ψL : Fin d₁ → ℝ) (ψH u : Fin d₂ → ℝ),
    (∑ b : Fin d₂, (u b) ^ 2) ≤ ((144 : ℝ) / (20449 : ℝ)) * (∑ a : Fin d₁, (ψL a) ^ 2) →
    -C * ((∑ a : Fin d₁, (ψL a) ^ 2) + (∑ b : Fin d₂, (ψH b) ^ 2)) ≤
      (∑ b : Fin d₂, (ψH b) ^ 2) + (2 : ℝ) * (∑ b : Fin d₂, u b * ψH b)

theorem target_bound : target_pred (1/143) := by
  refine ⟨by norm_num, ?_⟩
  intro dl dh lo hi u h
  have hsq : 0 ≤ ∑ b : Fin dh, ((144/143 : ℝ) * hi b + u b)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexpand :
      (∑ b : Fin dh, ((144/143 : ℝ) * hi b + u b)^2) =
       (20736/20449 : ℝ) * (∑ b : Fin dh, (hi b)^2) +
       (288/143 : ℝ) * (∑ b : Fin dh, u b * hi b) +
       (∑ b : Fin dh, (u b)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hcoupling : (∑ b : Fin dh, (u b)^2) ≤
      (144/20449 : ℝ) * (∑ a : Fin dl, (lo a)^2) := by
    convert h using 1
  rw [hexpand] at hsq
  nlinarith only [hcoupling, hsq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
