import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0637_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0637_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0637-markov-bernstein-chebyshev`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0637-markov-bernstein-chebyshev/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0637-markov-bernstein-chebyshev`) feeding `summit-markov-bernstein-chebyshev` (Chebyshev Minimax, Markov Brothers & Bohr Radius):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 23/17) -/
def w12_s0d_0637_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((23 : ℝ) / (17 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((23 : ℝ) / (17 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0637_spec := by
  intro n a b h
  have hv : Monovary a b := by
    intro i j hij
    by_contra! ha
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hij))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Fintype.card_fin] using hv.sum_mul_sum_le_card_mul_sum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
