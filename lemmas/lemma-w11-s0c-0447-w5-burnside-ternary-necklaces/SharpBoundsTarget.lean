/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0447_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0447_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0447-w5-burnside-ternary-necklaces`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0447-w5-burnside-ternary-necklaces/ (exclude .lake/) -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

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

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0447-w5-burnside-ternary-necklaces`) feeding `summit-w5-burnside-ternary-necklaces` (Burnside Ternary Necklace Counts N₃(n) = (1/n)∑_{d|n} φ(d)3^{n/d} Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 18, Offset 12) -/
def w11_s0c_0447_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((18 : ℝ) * M i j + (12 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((18 : ℝ) * M i j + (12 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0447_spec := by
  intro r c M
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using
    (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Fin r × Fin c => 1)
      (fun i => 18 * M i.1 i.2 + 12))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
