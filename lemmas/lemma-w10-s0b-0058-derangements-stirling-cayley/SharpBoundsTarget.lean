import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0058_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0058_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0058-derangements-stirling-cayley`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0058-derangements-stirling-cayley/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0058-derangements-stirling-cayley`) feeding `summit-derangements-stirling-cayley` (Derangements, Stirling, Eulerian, Cayley Trees & Erdős–Szekeres):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 18/3) -/
def w10_s0b_0058_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((18 : ℝ) / (3 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((36 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_0058_spec := by
  intro n x
  have hid : (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i)^2) - (∑ i : Fin n, x i)^2) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ((x i)^2 + (x j)^2 - 2 * x i * x j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  rw [hid]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
