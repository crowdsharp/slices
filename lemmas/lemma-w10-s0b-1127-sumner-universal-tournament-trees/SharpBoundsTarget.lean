/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1127_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1127_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1127-sumner-universal-tournament-trees`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1127-sumner-universal-tournament-trees/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- @donor: full-pairwise-square-variance | Complete-graph squared edge energy equals twice cardinality times the second moment minus the squared first moment. -/
section CrowdSharpDonor

theorem full_pairwise_square_variance {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, ∑ j, (x i - x j)^2 =
      2 * ((Fintype.card ι : ℝ) * (∑ i, x i^2) - (∑ i, x i)^2) := by
  have ha : (∑ i, ∑ _j : ι, x i^2) = (Fintype.card ι : ℝ) * (∑ i, x i^2) := by
    simp [Finset.mul_sum, nsmul_eq_mul]
  have hb : (∑ _i : ι, ∑ j, x j^2) = (Fintype.card ι : ℝ) * (∑ j, x j^2) := by
    simp [nsmul_eq_mul]
  have hcross : (∑ i, ∑ j, 2 * x i * x j) = 2 * (∑ i, x i)^2 := by
    calc
      (∑ i, ∑ j, 2 * x i * x j) = ∑ i, 2 * (x i * ∑ j, x j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, mul_assoc]
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [ha, hb, hcross]
  ring

example (x : Fin 3 → ℝ) :
    ∑ i, ∑ j, (x i - x j)^2 = 2 * (3 * (∑ i, x i^2) - (∑ i, x i)^2) := by
  simpa using full_pairwise_square_variance x

end CrowdSharpDonor
/- @end_donor -/


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1127-sumner-universal-tournament-trees`) feeding `summit-sumner-universal-tournament-trees` (Sumner's Universal Tournament Conjecture for All n ≥ 2 (Every (2n − 2)-Vertex Tournament Contains Every n-Vertex Oriented Tree)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 21/6) -/
def w10_s0b_1127_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((21 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((42 : ℝ) / (6 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1127_spec := by
  intro n x
  rw [full_pairwise_square_variance x, Fintype.card_fin]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
