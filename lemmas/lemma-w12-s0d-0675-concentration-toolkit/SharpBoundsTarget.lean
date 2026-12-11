/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0675_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0675_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0675-concentration-toolkit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0675-concentration-toolkit/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- @donor: finite-concordant-chebyshev-sums | Bounds the product of two sums using the nonnegative pairwise differences of concordant sequences. -/
section CrowdSharpDonor
namespace CrowdSharpConcordance

theorem orderedSumProduct {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i, a i) * (∑ i, b i) ≤ (Fintype.card ι : ℝ) * (∑ i, a i * b i) := by
  have hnon : 0 ≤ ∑ i, ∑ j, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => h i j))
  have hp (i j : ι) : (a i - a j) * (b i - b j) =
      a i * b i + a j * b j - (a i * b j + a j * b i) := by ring
  have hsum : (∑ i, ∑ j, (a i - a j) * (b i - b j)) =
      2 * ((Fintype.card ι : ℝ) * (∑ i, a i * b i) - (∑ i, a i) * (∑ i, b i)) := by
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum] at hnon
  linarith only [hnon]

example (x : Fin 2 → ℝ) : (∑ i, x i)^2 ≤ 2 * (∑ i, x i * x i) := by
  simpa only [pow_two, Fintype.card_fin, Nat.cast_ofNat] using orderedSumProduct x x
    (fun i j => mul_self_nonneg (x i - x j))

end CrowdSharpConcordance
end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0675-concentration-toolkit`) feeding `summit-concentration-toolkit` (Sub-Gaussian & Concentration Inequalities Toolkit (Hoeffding–Bernstein–Bennett)):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 20/18) -/
def w12_s0d_0675_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((20 : ℝ) / (18 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((20 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0675_spec := by
  intro n a b h
  have hsum := CrowdSharpConcordance.orderedSumProduct a b h
  rw [Fintype.card_fin] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 20/18)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
