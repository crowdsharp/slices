/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1216_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1216_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1216-pierce-birkhoff-piecewise-polynomial`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1216-pierce-birkhoff-piecewise-polynomial/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
  CrowdSharp Wildcard Donor `affine-weight-finite-cauchy` (verified_donor, reused 3x)
  Summary: Weighted Cauchy with positive or affine denominators on arbitrary finite sets
  Origin : lemma `lemma-w9-s0-0015-dirichlet-divisor` by @albenweeks
-/
/- @donor: affine-weight-finite-cauchy | Weighted Cauchy with positive or affine denominators on arbitrary finite sets -/
section CrowdSharpDonor

theorem crowdsharp_weighted_cauchy_pos {ι : Type*}
    (s : Finset ι) (d x : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, x i) ^ 2 ≤
      (∑ i ∈ s, (x i) ^ 2 / d i) * (∑ i ∈ s, d i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hd i hi).le
  · intro i hi
    exact (hd i hi).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hd i hi).ne']

theorem crowdsharp_weighted_cauchy_affine {ι : Type*}
    (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, x i) ^ 2 ≤
      (∑ i ∈ s, (x i) ^ 2 / (a * w i + b)) * (∑ i ∈ s, (a * w i + b)) := by
  apply crowdsharp_weighted_cauchy_pos
  intro i hi
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hw i hi)) hb

example :
    (∑ i : Fin 1, (2 : ℝ)) ^ 2 ≤
      (∑ i : Fin 1, (2 : ℝ) ^ 2 / (3 * 1 + 4)) * (∑ i : Fin 1, (3 * 1 + 4 : ℝ)) := by
  exact crowdsharp_weighted_cauchy_affine Finset.univ (fun _ : Fin 1 => 1)
    (fun _ => 2) 3 4 (by norm_num) (by norm_num) (by intros; norm_num)

end CrowdSharpDonor
/- @end_donor -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1216-pierce-birkhoff-piecewise-polynomial`) feeding `summit-pierce-birkhoff-piecewise-polynomials` (Pierce–Birkhoff Conjecture (Every Continuous Piecewise Polynomial on ℝ^n Is a Finite Sup-Inf of Polynomials)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 28, Shift m = 8) -/
def w10_s0b_1216_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (28 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (28 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1216_spec := by
  intro n a
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 28)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Fin n => 1) (fun i => a i + 8))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
