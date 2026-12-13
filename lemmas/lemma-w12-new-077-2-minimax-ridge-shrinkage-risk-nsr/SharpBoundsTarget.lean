import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_077_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_077_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-077-2-minimax-ridge-shrinkage-risk-nsr`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-077-2-minimax-ridge-shrinkage-risk-nsr/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-077-2-minimax-ridge-shrinkage-risk-nsr`) feeding `summit-w12-minimax-ridge-shrinkage-risk-nsr-7` (Distribution-Free All-(d, n) Minimax Tikhonov–Ridge Shrinkage MSE Theorem (NSR = 7)):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 14/8) -/
def w12_new_077_2_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((14 : ℝ) / (8 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((14 : ℝ) / (8 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_077_2_spec := by
  intro n a b h
  have first : (∑ i : Fin n, ∑ _j : Fin n, a i * b i) =
      (n : ℝ) * ∑ i : Fin n, a i * b i := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
  have second : (∑ _i : Fin n, ∑ j : Fin n, a j * b j) =
      (n : ℝ) * ∑ j : Fin n, a j * b j := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have cross : (∑ i : Fin n, ∑ j : Fin n, a i * b j) =
      (∑ i : Fin n, a i) * ∑ j : Fin n, b j := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have cross' : (∑ i : Fin n, ∑ j : Fin n, a j * b i) =
      (∑ i : Fin n, a i) * ∑ j : Fin n, b j := by
    rw [Finset.sum_comm, cross]
  have hid (i j : Fin n) : (a i - a j) * (b i - b j) =
      (a i * b i + a j * b j) - (a i * b j + a j * b i) := by ring
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => h i j))
  simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hn
  rw [first, second, cross, cross'] at hn
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
