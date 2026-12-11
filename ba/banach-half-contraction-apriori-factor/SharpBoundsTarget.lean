/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BanachHalfContractionAprioriFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BanachHalfContractionAprioriFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/banach-half-contraction-apriori-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Banach q = 1/2 Contraction A-Priori Geometric Tail Factor (`banach-half-contraction-apriori-factor`):
    Exact sharp a-priori tail factor C = 2 for q = 1/2 Banach contractions. -/
def BanachHalfContractionAprioriFactorBound (C : ℝ) : Prop :=
  ∀ (x : ℕ → ℝ) (x_star : ℝ),
    (∀ k : ℕ, |x (k + 1) - x_star| ≤ (1 / 2 : ℝ) * |x k - x_star|) →
    |x 0 - x_star| ≤ |x 1 - x 0| + |x 1 - x_star| →
    ∀ k : ℕ, |x k - x_star| ≤ C * ((1 / 2 : ℝ) ^ k) * |x 1 - x 0|

theorem target_bound : BanachHalfContractionAprioriFactorBound 2 := by
  intro x x_star hcontract htri k
  have hzero : |x 0 - x_star| ≤ 2 * |x 1 - x 0| := by
    have h := hcontract 0
    norm_num only [zero_add] at h
    linarith
  have hgeo (n : ℕ) : |x n - x_star| ≤ ((1 / 2 : ℝ)^n) * |x 0 - x_star| := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ (1 / 2 : ℝ) * |x n - x_star| := hcontract n
        _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ)^n) * |x 0 - x_star|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ((1 / 2 : ℝ)^k) * |x 0 - x_star| := hgeo k
    _ ≤ ((1 / 2 : ℝ)^k) * (2 * |x 1 - x 0|) :=
      mul_le_mul_of_nonneg_left hzero (pow_nonneg (by norm_num) _)
    _ = _ := by ring

private def testSequence : ℕ → ℝ
  | 0 => 2
  | 1 => 1
  | _ => 0

theorem coefficient_floor (C : ℝ) (h : BanachHalfContractionAprioriFactorBound C) : 2 ≤ C := by
  have ht (k : ℕ) : |testSequence (k + 1) - 0| ≤ (1/2 : ℝ) * |testSequence k - 0| := by
    cases k with
    | zero => norm_num [testSequence]
    | succ k => cases k <;> norm_num [testSequence]
  have h' := h testSequence 0 ht (by norm_num [testSequence]) 0
  norm_num [testSequence] at h'
  exact h'

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
