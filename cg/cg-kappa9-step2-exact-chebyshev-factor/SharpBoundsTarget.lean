/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CgKappa9Step2ExactChebyshevBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CgKappa9Step2ExactChebyshevBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cg/cg-kappa9-step2-exact-chebyshev-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact 2-Step Conjugate Gradient Minimax Error Factor at κ = 9 (1 / T₂(5/4) = 8/17 ≈ 0.47059) (`cg-kappa9-step2-exact-chebyshev-factor`):
    Smallest constant C ≥ 8/17 achieved as max_{λ ∈ [1, 9]} |1 + a λ + b λ²| by an explicit degree-2 residual polynomial. -/
def CgKappa9Step2ExactChebyshevBound (C : ℝ) : Prop :=
  0 < C ∧
  (∃ a b : ℝ, ∀ lam : ℝ, 1 ≤ lam → lam ≤ 9 → |1 + a * lam + b * lam ^ 2| ≤ C) ∧
  (∀ a b : ℝ, ∃ lam : ℝ, 1 ≤ lam ∧ lam ≤ 9 ∧ (8 / 17 : ℝ) ≤ |1 + a * lam + b * lam ^ 2|)

theorem target_bound : CgKappa9Step2ExactChebyshevBound (8/17) := by
  refine ⟨by norm_num,⟨-10/17,1/17,?_⟩,?_⟩
  · intro t hlo hhi
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (t-5)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  · intro a b
    by_contra! h
    have h₁ := (abs_lt.mp (h 1 (by norm_num) (by norm_num))).2
    have h₅ := (abs_lt.mp (h 5 (by norm_num) (by norm_num))).1
    have h₉ := (abs_lt.mp (h 9 (by norm_num) (by norm_num))).2
    norm_num at h₁ h₅ h₉
    linarith only [h₁,h₅,h₉]

theorem coefficient_floor (C : ℝ) (h : CgKappa9Step2ExactChebyshevBound C) : 8/17 ≤ C := by
  obtain ⟨a,b,hab⟩ := h.2.1
  obtain ⟨t,ht,ht',hlo⟩ := h.2.2 a b
  exact hlo.trans (hab t ht ht')

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
