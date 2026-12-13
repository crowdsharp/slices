import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0143_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0143_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0143-w1-sidon-sumfree-progression-free`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0143-w1-sidon-sumfree-progression-free/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0143-w1-sidon-sumfree-progression-free`) feeding `summit-w1-sidon-sumfree-progression-free` (Sidon B₂ Sets, Sum-Free Subsets & 3-AP-Free (Roth/Behrend) Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 21/5) -/
def w10_s0b_0143_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((21 : ℝ) / (5 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((42 : ℝ) / (5 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_0143_spec := by
  intro n x
  have hi (i : Fin n) :
      (∑ j : Fin n, (x i-x j)^2) =
        (n : ℝ) * (x i)^2 - (2*x i) * (∑ j : Fin n, x j) + ∑ j : Fin n, (x j)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
