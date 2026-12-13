/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1177_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1177_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1177-thomassen-3connected-longest-cycle-c`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1177-thomassen-3connected-longest-cycle-c/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- @donor: finite-lagrange-square-differences | Expresses ordered squared differences as a finite second moment minus the squared first moment. -/
section CrowdSharpDonor

theorem lagrange_pairwise_squares {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * ((Fintype.card ι : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  have h (i j : ι) :
      (x i - x j) ^ 2 = (x i) ^ 2 + (x j) ^ 2 - (2 * x i) * x j := by
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

example (x : Fin 3 → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * (3 * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using lagrange_pairwise_squares x

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1177-thomassen-3connected-longest-cycle-c`) feeding `summit-thomassen-3connected-longest-cycle-chord` (Thomassen's Longest-Cycle Chord Conjecture (Every Longest Cycle in a 3-Connected Graph Has a Chord)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 30/7) -/
def w10_s0b_1177_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((30 : ℝ) / (7 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((60 : ℝ) / (7 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1177_spec := by
  intro n x
  rw [lagrange_pairwise_squares, Fintype.card_fin]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
