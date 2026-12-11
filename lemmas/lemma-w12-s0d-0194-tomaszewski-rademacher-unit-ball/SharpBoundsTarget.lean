/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0194_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0194_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0194-tomaszewski-rademacher-unit-ball`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0194-tomaszewski-rademacher-unit-ball/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0194-tomaszewski-rademacher-unit-ball`) feeding `summit-tomaszewski-rademacher-unit-ball` (Tomaszewski's Rademacher Unit-Ball Concentration Theorem (Pr_{ε ∈ {±1}ⁿ}[|∑ ε_i a_i| ≤ ‖a‖₂] ≥ 1/2)):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 31/6) -/
def w12_s0d_0194_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((31 : ℝ) / (6 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((31 : ℝ) / (6 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0194_spec := by
  intro n a b h
  have hsum : (0 : ℝ) ≤ ∑ i, ∑ j, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => h i j))
  have hrow (i : Fin n) : (∑ j, (a i - a j) * (b i - b j)) =
      (n : ℝ) * (a i * b i) - a i * (∑ j, b j) -
        (∑ j, a j) * b i + ∑ j, a j * b j := by
    simp [sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, nsmul_eq_mul]
    ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
