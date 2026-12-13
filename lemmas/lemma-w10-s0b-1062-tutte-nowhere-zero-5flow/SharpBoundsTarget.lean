import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1062_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1062_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1062-tutte-nowhere-zero-5flow`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1062-tutte-nowhere-zero-5flow/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1062-tutte-nowhere-zero-5flow`) feeding `summit-tutte-nowhere-zero-5flow` (Tutte's Nowhere-Zero 5-Flow Conjecture for Bridgeless Graphs):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 38/4) -/
def w10_s0b_1062_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((38 : ℝ) / (4 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((76 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1062_spec := by
  intro n x
  have expand (i j : Fin n) : (x i - x j) ^ 2 = x i ^ 2 - (2 * x i) * x j + x j ^ 2 := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_mul]
  ring_nf
  rw [← Finset.sum_mul]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
