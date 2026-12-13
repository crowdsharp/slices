import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0469_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0469_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0469-w8-bakry-emery-log-sobolev`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0469-w8-bakry-emery-log-sobolev/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0469-w8-bakry-emery-log-sobolev`) feeding `summit-w8-bakry-emery-log-sobolev` (Bakry–Émery Curvature-Dimension Criterion (CD(ρ, ∞) Implies Log-Sobolev Inequality with Constant 2/ρ)):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 19/13) -/
def w12_s0d_0469_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((19 : ℝ) / (13 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((19 : ℝ) / (13 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0469_spec := by
  intro n a b h
  have concordant : Monovary a b := by
    intro i j hij
    exact sub_nonpos.mp (nonpos_of_mul_nonneg_left (h i j) (sub_neg.mpr hij))
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Fintype.card_fin] using concordant.sum_mul_sum_le_card_mul_sum)
    (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
