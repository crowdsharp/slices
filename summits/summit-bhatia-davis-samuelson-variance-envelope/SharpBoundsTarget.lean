/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-bhatia-davis-samuelson-variance-envelope`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-bhatia-davis-samuelson-variance-envelope/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Bhatia–Davis (M − μ)(μ − m) Sharp Variance Envelope & Samuelson's √(n − 1) Sample Outlier Bound (`summit-bhatia-davis-samuelson-variance-envelope`):
    Every random variable X ∈ [m, M] with mean μ has Var(X) ≤ (M − μ)(μ − m) (strictly sharper than Popoviciu's (M − m)² / 4 whenever μ ≠ (M + m)/2!), and every finite sample x₁..x_n ∈ ℝ with sample mean x̄ and variance s² = (1/n) ∑ (x_i − x̄)² obeys Samuelson's exact outlier cap |x_i − x̄| ≤ √(n − 1) · s!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-bhatia-davis-samuelson-variance-envelope/`. -/
def target_conjecture : Prop :=
  -- (1) Bhatia-Davis Sharp Asymmetric Variance Bound AND (2) Samuelson's Exact Sample Z-Score Bound:
  (∀ (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ),
    (∀ i : Fin n, 0 ≤ p i ∧ m ≤ X i ∧ X i ≤ M) →
    (∑ i : Fin n, p i = 1) →
    let μ := ∑ i : Fin n, p i * X i
    (∑ i : Fin n, p i * ((X i - μ) ^ 2)) ≤ (M - μ) * (μ - m)) ∧
  (∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    let xbar := (∑ j : Fin (n + 1), x j) / ((n + 1 : ℕ) : ℝ)
    ((x i - xbar) ^ 2) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (∑ j : Fin (n + 1), ((x j - xbar) ^ 2)))

theorem target_theorem : target_conjecture := by
  constructor
  · intro n p X m M hX hp
    let μ : ℝ := ∑ i, p i * X i
    have hnonneg : 0 ≤ ∑ i, p i * ((M - X i) * (X i - m)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hX i).1
        (mul_nonneg (sub_nonneg.mpr (hX i).2.2) (sub_nonneg.mpr (hX i).2.1))
    have hcalc : (∑ i, p i * ((X i - μ) ^ 2)) + (∑ i, p i * ((M - X i) * (X i - m))) =
        (M - μ) * (μ - m) := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ i, (p i * (μ ^ 2 - M * m) + (M + m - 2 * μ) * (p i * X i)) :=
          Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]
          change μ ^ 2 - M * m + (M + m - 2 * μ) * μ = _
          ring
    change (∑ i, p i * ((X i - μ) ^ 2)) ≤ _
    linarith
  · intro n x i
    classical
    let μ : ℝ := (∑ j, x j) / ((n + 1 : ℕ) : ℝ)
    let y (j : Fin (n + 1)) := x j - μ
    let others := (Finset.univ : Finset (Fin (n + 1))).erase i
    have hk : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hy : ∑ j, y j = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, μ]
      field_simp [hk.ne'] <;> ring
    have hrem : (∑ j ∈ others, y j) = -y i := by
      have h := Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
      change (∑ j ∈ others, y j) + y i = _ at h
      rw [hy] at h
      linarith
    have hsq : (∑ j ∈ others, (y j) ^ 2) + (y i) ^ 2 = ∑ j, (y j) ^ 2 :=
      Finset.sum_erase_add Finset.univ (fun j => (y j) ^ 2) (Finset.mem_univ i)
    have hcard : others.card = n := by simp [others, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hCS := sq_sum_le_card_mul_sum_sq (s := others) (f := y)
    rw [hrem, neg_sq, hcard] at hCS
    change (y i) ^ 2 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ j, (y j) ^ 2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hk).2
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_eq hsq) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

end SharpBounds

#print axioms SharpBounds.target_theorem
