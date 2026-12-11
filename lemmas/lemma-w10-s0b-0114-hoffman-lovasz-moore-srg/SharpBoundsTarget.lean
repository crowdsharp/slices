import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0114_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0114_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0114-hoffman-lovasz-moore-srg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0114-hoffman-lovasz-moore-srg/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0114-hoffman-lovasz-moore-srg`) feeding `summit-hoffman-lovasz-moore-srg` (Hoffman Ratio, Lovász Theta, Paley & Moore Strongly Regular Graphs Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 33/4) -/
def w10_s0b_0114_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((33 : ℝ) / (4 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((66 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_0114_spec := by
  intro n x
  have h₁ : (∑ i : Fin n, ∑ _j : Fin n, (x i)^2) = (n:ℝ) * ∑ i : Fin n, (x i)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have h₂ : (∑ _i : Fin n, ∑ j : Fin n, (x j)^2) = (n:ℝ) * ∑ j : Fin n, (x j)^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      (∑ i : Fin n, ∑ j : Fin n, ((x i)^2 + (x j)^2 - 2*(x i*x j))) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h₁, h₂]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
