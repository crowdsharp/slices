/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KellyNumeraireEvalueExpectationCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KellyNumeraireEvalueExpectationCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/kelly-numeraire-evalue-expectation-cap/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kelly Numéraire Portfolio Wealth-Ratio Expectation Ceiling (E[⟨w, R⟩ / ⟨w*, R⟩] ≤ C = 1 for All Competing Portfolios w ∈ Δ_d) (`kelly-numeraire-evalue-expectation-cap`):
    Exact sharp expectation ceiling C = 1 on the wealth ratio of any rival portfolio against the Kelly numeraire. -/
def KellyNumeraireEvalueExpectationCapBound (C : ℝ) : Prop :=
  ∀ (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ) (w_star w : Fin d → ℝ),
    1 ≤ S → 1 ≤ d →
    (∀ s : Fin S, 0 < p s) → (∑ s : Fin S, p s = 1) →
    (∀ s : Fin S, ∀ j : Fin d, 0 < R s j) →
    (∀ j : Fin d, 0 ≤ w_star j ∧ 0 ≤ w j) →
    (∑ j : Fin d, w_star j = 1) → (∑ j : Fin d, w j = 1) →
    (∀ j : Fin d, (∑ s : Fin S, p s * ((R s j) / (∑ k : Fin d, w_star k * R s k))) ≤ 1) →
    (∑ s : Fin S, p s * ((∑ j : Fin d, w j * R s j) / (∑ k : Fin d, w_star k * R s k))) ≤ C

private theorem ratio (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ)
    (v : Fin S → ℝ) (w : Fin d → ℝ) (hw : ∀ j, 0≤w j) (hw₀ : ∑ j : Fin d, w j=1)
    (hr : ∀ j, (∑ s : Fin S, p s*(R s j/v s))≤1) :
    (∑ s : Fin S, p s*((∑ j : Fin d, w j*R s j)/v s))≤1 := by
  calc
    _ = ∑ s : Fin S, ∑ j : Fin d, w j*(p s*(R s j/v s)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j : Fin d, w j*(∑ s : Fin S, p s*(R s j/v s)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j : Fin d, w j*1 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hr j) (hw j))
    _ = _ := by simpa using hw₀

theorem target_bound : KellyNumeraireEvalueExpectationCapBound 1 := by
  intro S d p R w_star w _ _ _ _ _ hw _ hsum hr
  exact ratio S d p R (fun s => ∑ j : Fin d, w_star j*R s j) w (fun j => (hw j).2) hsum hr

theorem coefficient_floor (C : ℝ) (h : KellyNumeraireEvalueExpectationCapBound C) : 1 ≤ C := by
  have hh := h 1 1 (fun _ => 1) (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    (by decide) (by decide) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
