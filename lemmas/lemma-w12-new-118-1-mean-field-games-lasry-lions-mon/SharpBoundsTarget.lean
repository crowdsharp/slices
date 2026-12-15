import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Monovary
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_118_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_118_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-118-1-mean-field-games-lasry-lions-mon`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-118-1-mean-field-games-lasry-lions-mon/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-118-1-mean-field-games-lasry-lions-mon`) feeding `summit-w12-mean-field-games-lasry-lions-monotonicity-convergence-frontier` (Lasry–Lions Monotone Mean-Field Game Finite-Player N^{-1/d} Convergence Frontier):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 13/11) -/
def w12_new_118_1_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((13 : ℝ) / (11 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((13 : ℝ) / (11 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_118_1_spec := by
  intro n a b h
  have hm : Monovary a b := monovary_iff_forall_mul_nonneg.mpr fun i j => h j i
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg 13) (Nat.cast_nonneg 11))
  simpa only [Fintype.card_fin] using hm.sum_mul_sum_le_card_mul_sum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
