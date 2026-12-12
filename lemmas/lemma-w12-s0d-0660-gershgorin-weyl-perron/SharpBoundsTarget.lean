import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0660-gershgorin-weyl-perron`) feeding `summit-gershgorin-weyl-perron` (Gershgorin, Weyl, Hoffman–Wielandt & Perron–Frobenius):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 5/18) -/
def w12_s0d_0660_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((5 : ℝ) / (18 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((5 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0660_spec := by
  intro n a b h
  have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i-a j)*(b i-b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => h i j))
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at hs
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hs]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
