/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0283_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0283_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0283-borodin-kostochka-chromatic-delta-mi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0283-borodin-kostochka-chromatic-delta-mi/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.Basic

/- @donor: finite-lagrange-square-differences | Expresses ordered squared differences as a finite second moment minus the squared first moment. -/
section CrowdSharpDonor

theorem lagrange_pairwise_squares {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * ((Fintype.card ι : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  have h (i j : ι) :
      (x i - x j) ^ 2 = (x i) ^ 2 + (x j) ^ 2 - (2 * x i) * x j := by ring1
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring1

example (x : Fin 3 → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * (3 * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using lagrange_pairwise_squares x

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0283-borodin-kostochka-chromatic-delta-mi`) feeding `summit-borodin-kostochka-chromatic-delta-minus-one` (Borodin–Kostochka Conjecture (Δ(G) ≥ 9 and ω(G) < Δ(G) Imply χ(G) ≤ Δ(G) − 1)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 38/8) -/
def w12_s0d_0283_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((38 : ℝ) / (8 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((76 : ℝ) / (8 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0283_spec := by
  intro n x
  rw [lagrange_pairwise_squares, Fintype.card_fin]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
