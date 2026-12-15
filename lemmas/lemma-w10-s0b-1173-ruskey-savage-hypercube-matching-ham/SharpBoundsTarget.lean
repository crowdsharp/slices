/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1173_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1173_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1173-ruskey-savage-hypercube-matching-ham`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1173-ruskey-savage-hypercube-matching-ham/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1173-ruskey-savage-hypercube-matching-ham`) feeding `summit-ruskey-savage-hypercube-matching-hamiltonian` (Ruskey–Savage Hypercube Matching Extension Conjecture (Every Matching in Q_d Extends to a Hamiltonian Cycle)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 26/7) -/
def w10_s0b_1173_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((26 : ℝ) / (7 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((52 : ℝ) / (7 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1173_spec := by
  intro n x
  have h : (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
