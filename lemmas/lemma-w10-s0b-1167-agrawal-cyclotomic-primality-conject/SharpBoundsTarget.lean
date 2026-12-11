/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1167_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1167_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1167-agrawal-cyclotomic-primality-conject`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1167-agrawal-cyclotomic-primality-conject/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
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

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1167-agrawal-cyclotomic-primality-conject`) feeding `summit-agrawal-cyclotomic-primality-conjecture` (Agrawal's Cyclotomic Primality Conjecture ((X − 1)^n ≡ X^n − 1 (mod n, X^r − 1) Characterizes Primes)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 20, Shift m = 7) -/
def w10_s0b_1167_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (20 : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ))) ^ 2 ≤
      (20 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1167_spec := by
  intro n a
  have h := crowdsharp_weighted_cauchy_affine Finset.univ (fun _ : Fin n => 0)
    (fun i => a i + 7) 0 1 (by norm_num) (by norm_num) (by intros; norm_num)
  have h' : (∑ i : Fin n, (a i + 7)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 7) ^ 2) := by
    simpa [mul_comm] using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 20)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
