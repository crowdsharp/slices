/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b59-laguerre-samuelson-n4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- @donor: centered-coordinate-variance-bound | An arbitrary finite mean-centered array has the sharp first-coordinate variance bound. -/
namespace CrowdSharpSamuelson

theorem centered_bound (n : ℕ) (y : Fin (n + 1) → ℝ)
    (h : (∑ i, y i) = 0) :
    (y 0)^2 ≤ (n : ℝ) * ∑ i : Fin n, (y i.succ)^2 := by
  rw [Fin.sum_univ_succ] at h
  have hzero : y 0 = -(∑ i : Fin n, y i.succ) := by linarith
  simpa [hzero] using (sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := fun i : Fin n => y i.succ))

theorem mean_centered_bound (n : ℕ) (r : Fin (n + 1) → ℝ) :
    let μ := (∑ i, r i) / ((n : ℝ) + 1)
    (r 0 - μ)^2 ≤ (n : ℝ) * ((∑ i, (r i - μ)^2) / ((n : ℝ) + 1)) := by
  intro μ
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hsum : (∑ i, (r i - μ)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    dsimp [μ]
    field_simp
    ring
  have h := centered_bound n (fun i => r i - μ) hsum
  rw [Fin.sum_univ_succ]
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hp).2 (by nlinarith only [h])

theorem samuelson_bound (n : ℕ) (r : Fin (n + 1) → ℝ) (C : ℝ)
    (hC : (n : ℝ) ≤ C^2) :
    let μ := (∑ i, r i) / ((n : ℝ) + 1)
    (r 0 - μ)^2 ≤ C^2 * ((∑ i, (r i - μ)^2) / ((n : ℝ) + 1)) := by
  intro μ
  exact (mean_centered_bound n r).trans (mul_le_mul_of_nonneg_right hC (by positivity))

example (r : Fin 2 → ℝ) (h : (∑ i, r i) = 0) :
    (r 0)^2 ≤ (r 1)^2 := by
  simpa using centered_bound 1 r h

end CrowdSharpSamuelson
/- @end_donor -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Laguerre–Samuelson Real-Root Spread (`n = 4`):
    for any `4` reals `r`, `(r 0 - μ)² ≤ C² · ((1/4) ∑ (r_i - μ)²)` (exact `C = √(4 - 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ r : Fin 4 → ℝ,
    let μ := (∑ i : Fin 4, r i) / (4 : ℝ)
    (r 0 - μ) ^ 2 ≤ C ^ 2 * ((∑ i : Fin 4, (r i - μ) ^ 2) / (4 : ℝ))

theorem target_bound : target_pred (1732050807568877293527447 / 1000000000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro r
  have h := CrowdSharpSamuelson.samuelson_bound 3 r (1732050807568877293527447 / 1000000000000000000000000 : ℝ) (by norm_num)
  norm_num at h ⊢
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
