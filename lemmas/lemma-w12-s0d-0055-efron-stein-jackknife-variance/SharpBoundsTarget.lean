/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0055_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0055_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0055-efron-stein-jackknife-variance`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0055-efron-stein-jackknife-variance/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0055-efron-stein-jackknife-variance`) feeding `summit-efron-stein-jackknife-variance` (Efron–Stein Product-Cube Variance Subadditivity & Bounded-Difference Variance Bound):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 15/3) -/
def w12_s0d_0055_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((15 : ℝ) / (3 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((15 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0055_spec := by
  intro n a b hab
  have hrow (i : Fin n) :
      (∑ j, (a i - a j) * (b i - b j)) =
        (n : ℝ) * (a i * b i) - a i * (∑ j, b j) -
          (∑ j, a j) * b i + ∑ j, a j * b j := by
    calc
      _ = ∑ j : Fin n, (a i * b i - a i * b j - a j * b i + a j * b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, nsmul_eq_mul]
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (f := fun i =>
    ∑ j : Fin n, (a i - a j) * (b i - b j)) (fun i _ => Finset.sum_nonneg (fun j _ => hab i j))
  simp_rw [hrow] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith

#print axioms target_lemma

end CrowdSharp.Lemmas
