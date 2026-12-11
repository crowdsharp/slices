/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-cassels-reverse-cauchy-5-31/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: weighted-cassels-on-ratio-interval | Sharp weighted reverse Cauchy bound for a positive ratio interval.
-/
private theorem cassels {n : ℕ} (w x y : Fin n → ℝ) (lo hi : ℝ)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ y i ∧ lo * y i ≤ x i ∧ x i ≤ hi * y i) :
    (∑ i, w i * (x i)^2) * (∑ i, w i * (y i)^2) ≤
      ((lo+hi)^2 / (4 * (lo*hi))) * (∑ i, w i*x i*y i)^2 := by
  let A : ℝ := ∑ i, w i * (x i)^2
  let B : ℝ := ∑ i, w i * (y i)^2
  let L : ℝ := ∑ i, w i*x i*y i
  change A * B ≤ ((lo+hi)^2 / (4 * (lo*hi))) * L^2
  have point (i : Fin n) : w i * (x i)^2 + lo*hi * (w i * (y i)^2) ≤
      (lo+hi) * (w i*x i*y i) := by
    obtain ⟨hw, _, hl, hu⟩ := h i
    have hp := mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    nlinarith only [hp]
  have sumBound : A + lo*hi * B ≤ (lo+hi) * L := by
    dsimp [A, B, L]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => point i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (sq_nonneg _)
  have hden : 0 < 4 * (lo*hi) := mul_pos (by norm_num) (mul_pos hlo hhi)
  have hscaled := mul_nonneg (mul_nonneg hden.le hB) (sub_nonneg.mpr sumBound)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).2
  nlinarith only [hscaled, sq_nonneg ((lo+hi)*L - 2*(lo*hi)*B)]

example {n : ℕ} (w x y : Fin n → ℝ)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 4*y i) :
    (∑ i, w i * (x i)^2) * (∑ i, w i * (y i)^2) ≤
      (25 / 16) * (∑ i, w i*x i*y i)^2 := by
  have hb := cassels w x y 1 4 (by norm_num) (by norm_num) (by simpa only [one_mul])
  norm_num at hb ⊢
  exact hb
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-cassels-reverse-cauchy-5-31` — Matrix Analysis · Cassels–Kantorovich Conditioning):
    Cassels Weighted Multiplicative Reverse Cauchy–Schwarz Constant on Ratio Cone [5, 31].
    J. W. S. Cassels's (1951) exact weighted multiplicative reverse Cauchy–Schwarz constant (p+q)²/(4pq) = 324/155 for ratio cone [5, 31], sharpening the uncoupled ratio bound (p/q)² = 961/25. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ y i ∧ (5 : ℝ) * y i ≤ x i ∧ x i ≤ (31 : ℝ) * y i) →
    (∑ i : Fin n, w i * (x i) ^ 2) * (∑ i : Fin n, w i * (y i) ^ 2) ≤
      C * (∑ i : Fin n, w i * x i * y i) ^ 2

theorem target_bound : target_pred (324/155) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x y h
  have hb := cassels w x y 5 31 (by norm_num) (by norm_num) (by simpa only [one_mul])
  norm_num at hb ⊢
  exact hb

end SharpBounds

#print axioms SharpBounds.target_bound
