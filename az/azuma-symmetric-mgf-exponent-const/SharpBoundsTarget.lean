/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AzumaSymmetricMgfExponentConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AzumaSymmetricMgfExponentConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/az/azuma-symmetric-mgf-exponent-const/ (exclude .lake/) -/

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Azuma Zero-Mean Bounded-Increment CGF Constant (𝔼[e^{sX}] ≤ exp(C · s² c²)) (`azuma-symmetric-mgf-exponent-const`):
    Exact sharp constant C = 1/2 in E[exp(s X)] <= exp(C * s^2 * c^2) for zero-mean [-c, c]-bounded increments. -/
def AzumaSymmetricMgfExponentConstBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ),
    0 ≤ c →
    (∀ i : Fin m, 0 ≤ p i ∧ |x i| ≤ c) →
    (∑ i : Fin m, p i = 1) →
    (∑ i : Fin m, p i * x i = 0) →
    (∑ i : Fin m, p i * Real.exp (s * x i)) ≤ Real.exp (C * (s ^ 2) * (c ^ 2))

private theorem chordAverage (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ) (hc : 0 < c)
    (hb : ∀ i, 0 ≤ p i ∧ |x i| ≤ c) (hp : ∑ i, p i = 1) (hz : ∑ i, p i * x i = 0) :
    (∑ i, p i * Real.exp (s * x i)) ≤ Real.cosh (s*c) := by
  have hpoint (i : Fin m) :
      Real.exp (s*x i) ≤ Real.cosh (s*c) + (x i/c)*Real.sinh (s*c) := by
    have ha : |x i/c| ≤ 1 := by
      rw [abs_div, abs_of_pos hc]
      exact (div_le_iff₀ hc).2 (by simpa only [one_mul] using (hb i).2)
    have he : (x i/c)*(s*c) = s*x i := by field_simp [hc.ne']
    simpa only [he] using Real.exp_mul_le_cosh_add_mul_sinh ha (s*c)
  have hzero : (∑ i, p i * (x i/c)) = 0 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
  calc
    _ ≤ ∑ i, p i * (Real.cosh (s*c) + (x i/c)*Real.sinh (s*c)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hb i).1)
    _ = _ := by
      simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        hp, hzero, one_mul, zero_mul, add_zero]

theorem target_bound : AzumaSymmetricMgfExponentConstBound (1/2) := by
  intro m p x c s hc hb hp hz
  rcases hc.eq_or_lt with he | hp'
  · have hc₀ : c = 0 := he.symm
    subst c
    have hx (i : Fin m) : x i = 0 :=
      abs_eq_zero.mp (le_antisymm (hb i).2 (abs_nonneg _))
    simp [hx, hp]
  · have he : (s*c)^2/2 = (1/2:ℝ)*s^2*c^2 := by ring
    exact (chordAverage m p x c s hp' hb hp hz).trans
      (by rw [← he]; exact Real.cosh_le_exp_half_sq _)

private theorem cosh_lower (t : ℝ) : 1 + t^2/2 ≤ Real.cosh t := by
  have h := (Real.hasSum_cosh t).summable.sum_le_tsum (Finset.range 2)
    (fun k _ => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _) (Nat.cast_nonneg _))
  rw [(Real.hasSum_cosh t).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem coefficient_floor (C : ℝ) (h : AzumaSymmetricMgfExponentConstBound C) : 1/2 ≤ C := by
  let x (i : Fin 2) : ℝ := if i = 0 then 1 else -1
  have ht (s : ℝ) : Real.cosh s ≤ Real.exp (C*s^2) := by
    have hb : ∀ i : Fin 2, (0:ℝ) ≤ 1/2 ∧ |x i| ≤ 1 := by
      intro i
      fin_cases i <;> norm_num [x]
    have hh := h 2 (fun _ => 1/2) x 1 s (by norm_num) hb
      (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two, x])
    rw [Real.cosh_eq]
    norm_num [Fin.sum_univ_two, x] at hh
    linarith only [hh]
  have hC : 0 ≤ C := by
    have h' : (1:ℝ) ≤ Real.exp C := by
      simpa only [one_pow, mul_one] using
        (show (1:ℝ) ≤ Real.cosh 1 from (by norm_num : (1:ℝ) ≤ 1+1^2/2).trans (cosh_lower 1)).trans (ht 1)
    exact Real.one_le_exp_iff.mp h'
  by_contra! hC'
  let a : ℝ := 1/2-C
  have ha : 0 < a := by dsimp [a]; linarith
  have hca : 0 ≤ C*a := mul_nonneg hC ha.le
  have hac : C*a < 2 := by dsimp [a]; nlinarith [sq_nonneg C]
  have H := (cosh_lower (Real.sqrt a)).trans (ht (Real.sqrt a))
  rw [Real.sq_sqrt ha.le] at H
  have H' := (le_div_iff₀ (sub_pos.mpr hac)).mp
    (H.trans (Real.exp_le_two_add_div_two_sub hca hac))
  have hp : 0 < a*(a*(2-C/2)) := mul_pos ha (mul_pos ha (by linarith))
  dsimp [a] at H' hp
  nlinarith only [H', hp]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
