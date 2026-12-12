import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0662_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0662_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0662-bottcher-wenzel-lieb-thirring`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0662-bottcher-wenzel-lieb-thirring/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0662-bottcher-wenzel-lieb-thirring`) feeding `summit-bottcher-wenzel-lieb-thirring` (Böttcher–Wenzel Commutator, Lieb–Thirring & Numerical Radius):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 7/18) -/
def w12_s0d_0662_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((7 : ℝ) / (18 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((7 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0662_spec := by
  intro n a b h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j
  have hinner (i : Fin n) :
      (∑ j : Fin n, (a i-a j)*(b i-b j)) =
        (n:ℝ)*(a i*b i) - a i*(∑ j, b j) - (∑ j, a j)*b i + ∑ j, a j*b j := by
    calc
      _ = ∑ j : Fin n, (a i*b i - a i*b j - a j*b i + a j*b j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [hsum]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
