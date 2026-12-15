/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0032_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0032_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0032-ucb-hoeffding-bandit-regret`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0032-ucb-hoeffding-bandit-regret/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev

/- @donor: finite-concordant-chebyshev-sums | Bounds the product of two sums using the nonnegative pairwise differences of concordant sequences. -/
section CrowdSharpDonor
namespace CrowdSharpConcordance

theorem orderedSumProduct {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i, a i) * (∑ i, b i) ≤ (Fintype.card ι : ℝ) * (∑ i, a i * b i) := by
  have hm : Monovary a b := monovary_iff_forall_mul_nonneg.mpr fun i j => h j i
  exact hm.sum_mul_sum_le_card_mul_sum

example (x : Fin 2 → ℝ) : (∑ i, x i)^2 ≤ 2 * (∑ i, x i * x i) := by
  simpa only [pow_two, Fintype.card_fin, Nat.cast_ofNat] using orderedSumProduct x x
    (fun i j => mul_self_nonneg (x i - x j))

end CrowdSharpConcordance
end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0032-ucb-hoeffding-bandit-regret`) feeding `summit-ucb-hoeffding-bandit-regret` (Auer–Cesa-Bianchi–Fischer UCB Optimistic Pull Bound & Minimax √(K T) Bandit Regret Theorem):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 33/2) -/
def w12_s0d_0032_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((33 : ℝ) / (2 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((33 : ℝ) / (2 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0032_spec := by
  intro n a b h
  have hsum := CrowdSharpConcordance.orderedSumProduct a b h
  rw [Fintype.card_fin] at hsum
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg 33) (Nat.cast_nonneg 2))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
