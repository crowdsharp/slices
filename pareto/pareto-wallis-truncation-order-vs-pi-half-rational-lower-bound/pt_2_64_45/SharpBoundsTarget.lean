import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: wallis-strict-half-pi-bracket | Strict rational Wallis product bracket for every positive truncation -/
open Finset

namespace CrowdSharpWallis

noncomputable def finiteProduct (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, ((4 * k * k : ℕ) : ℝ) / ((4 * k * k - 1 : ℕ) : ℝ)

theorem finite_product_eq_W (n : ℕ) : finiteProduct n = Real.Wallis.W n := by
  induction n with
  | zero => simp [finiteProduct, Real.Wallis.W]
  | succ n ih =>
    unfold finiteProduct at ih ⊢
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1), ih, Real.Wallis.W_succ]
    congr 1
    have hp : 0 < 4 * (n+1) * (n+1) := by positivity
    have hnat : 1 ≤ 4 * (n+1) * (n+1) := by omega
    rw [Nat.cast_sub hnat]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring


noncomputable def upperEnvelope (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) * Real.Wallis.W n

private theorem upper_succ (n : ℕ) :
    upperEnvelope (n+1) = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * Real.Wallis.W n := by
  unfold upperEnvelope
  rw [Real.Wallis.W_succ]
  push_cast
  have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
  have h2 : 0 < 2 * (n : ℝ) + 2 := by positivity
  have h3 : 0 < 2 * (n : ℝ) + 3 := by positivity
  field_simp [h1.ne', h2.ne', h3.ne'] <;> ring

private theorem pi_half_le_upper_succ (n : ℕ) : Real.pi / 2 ≤ upperEnvelope (n+1) := by
  rw [upper_succ, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have h := Real.Wallis.le_W n
  rw [div_mul_eq_mul_div] at h
  have ht := (div_le_iff₀ (by positivity)).mp h
  simpa only [mul_comm] using ht

private theorem upper_succ_lt (n : ℕ) : upperEnvelope (n+1+1) < upperEnvelope (n+1) := by
  rw [upper_succ (n+1), upper_succ n, Real.Wallis.W_succ]
  push_cast
  have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
  have h3 : 0 < 2 * (n : ℝ) + 3 := by positivity
  have hg : (2*(n:ℝ)+2) / (2*(n:ℝ)+1) * ((2*(n:ℝ)+2) / (2*(n:ℝ)+3)) *
      ((2*((n:ℝ)+1)+2)/(2*((n:ℝ)+1)+1)) < (2*(n:ℝ)+2)/(2*(n:ℝ)+1) := by
    have hp : 0 < 2 * ((n : ℝ) + 1) + 1 := by positivity
    field_simp [h1, h3, hp]
    nlinarith [sq_nonneg (n : ℝ), pow_nonneg (show 0 ≤ (n : ℝ) by positivity) 3]
  convert mul_lt_mul_of_pos_right hg (Real.Wallis.W_pos n) using 1 <;> ring

theorem wallis_bracket (n : ℕ) (hn : 1 ≤ n) :
    finiteProduct n < Real.pi / 2 ∧
      Real.pi / 2 < ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) * finiteProduct n := by
  rw [finite_product_eq_W]
  constructor
  · apply lt_of_lt_of_le _ (Real.Wallis.W_le (n+1))
    rw [Real.Wallis.W_succ, ← mul_one (Real.Wallis.W n), mul_assoc, one_mul]
    apply mul_lt_mul_of_pos_left _ (Real.Wallis.W_pos n)
    have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
    have h3 : 0 < 2 * (n : ℝ) + 3 := by positivity
    rw [div_mul_div_comm]
    apply (lt_div_iff₀ (mul_pos h1 h3)).mpr
    nlinarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (pi_half_le_upper_succ (k+1)).trans_lt (upper_succ_lt k)

end CrowdSharpWallis

example : CrowdSharpWallis.finiteProduct 1 < Real.pi / 2 :=
  (CrowdSharpWallis.wallis_bracket 1 (by decide)).1

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-wallis-truncation-order-vs-pi-half-rational-lower-bound`) -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Wallis Product Factors n vs. Certified Rational Lower Bound W_n for π / 2 (`pareto-wallis-truncation-order-vs-pi-half-rational-lower-bound`):
    2D Wallis factor count n ∈ {2, 3, 4} vs. exact rational lower bound W_n for π / 2. -/
noncomputable def wallisProd (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, ((4 * k * k : ℕ) : ℝ) / ((4 * k * k - 1 : ℕ) : ℝ)

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ (64 : ℝ) / 45 ≤ y ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 4 ∧
    (n : ℝ) ≤ x ∧ y ≤ wallisProd n

theorem target_point : pareto_pred (2) (64/45) := by
  refine ⟨by norm_num, le_rfl, 2, by decide, by decide, by norm_num, ?_⟩
  unfold wallisProd
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 1+1)
    (fun k : ℕ => ((4 * k * k : ℕ) : ℝ) / ((4 * k * k - 1 : ℕ) : ℝ))]
  norm_num [Finset.Icc_self]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
