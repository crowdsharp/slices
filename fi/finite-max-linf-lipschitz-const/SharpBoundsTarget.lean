/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FiniteMaxLinfLipschitzConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FiniteMaxLinfLipschitzConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/finite-max-linf-lipschitz-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Finite Action-Maximization ℓ_∞ Nonexpansiveness Constant (|max_a f(a) − max_a g(a)| ≤ C · max_a |f(a) − g(a)|) (`finite-max-linf-lipschitz-const`):
    Exact sharp sup-norm Lipschitz constant C = 1 of the finite maximum operator. -/
def FiniteMaxLinfLipschitzConstBound (C : ℝ) : Prop :=
  ∀ (A : ℕ) (f g : Fin A → ℝ) (mf mg D : ℝ),
    1 ≤ A → 0 ≤ D →
    (∀ a : Fin A, |f a - g a| ≤ D) →
    (∀ a : Fin A, f a ≤ mf) → (∃ a : Fin A, mf = f a) →
    (∀ a : Fin A, g a ≤ mg) → (∃ a : Fin A, mg = g a) →
    |mf - mg| ≤ C * D

private theorem maxLip {A : ℕ} (f g : Fin A → ℝ) (mf mg D : ℝ)
    (hDiff : ∀ a, |f a - g a| ≤ D)
    (hf : ∀ a, f a ≤ mf) (hf' : ∃ a, mf = f a)
    (hg : ∀ a, g a ≤ mg) (hg' : ∃ a, mg = g a) : |mf-mg| ≤ D := by
  obtain ⟨a, ha⟩ := hf'
  obtain ⟨b, hb⟩ := hg'
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₀ := (abs_le.mp (hDiff b)).1
    linarith [hf b]
  · have h₁ := (abs_le.mp (hDiff a)).2
    linarith [hg a]

theorem target_bound : FiniteMaxLinfLipschitzConstBound 1 := by
  intro A f g mf mg D _ _ hD hf hf' hg hg'
  rw [one_mul]
  exact maxLip f g mf mg D hD hf hf' hg hg'

theorem coefficient_floor (C : ℝ) (h : FiniteMaxLinfLipschitzConstBound C) : 1 ≤ C := by
  have hf := h 1 (fun _ => 1) (fun _ => 0) 1 0 1 (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => le_rfl) ⟨0, rfl⟩ (fun _ => le_rfl) ⟨0, rfl⟩
  simpa using hf

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
