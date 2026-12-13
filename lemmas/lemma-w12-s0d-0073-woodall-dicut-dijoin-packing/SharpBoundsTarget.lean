import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0073_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0073_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0073-woodall-dicut-dijoin-packing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0073-woodall-dicut-dijoin-packing/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0073-woodall-dicut-dijoin-packing`) feeding `summit-woodall-dicut-dijoin-packing` (Woodall's Directed-Cut vs. Disjoint-Dijoin Packing Duality Conjecture (τ_dicut = ν_dijoin)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 33/3) -/
def w12_s0d_0073_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((33 : ℝ) / (3 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((66 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0073_spec := by
  intro n x
  have h : (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i)^2) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, (x i^2 + x j^2 - (2*x i)*x j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
        rw [show (∑ i : Fin n, 2 * x i * ∑ j : Fin n,x j) =
          2 * (∑ i : Fin n,x i) * ∑ j : Fin n,x j by rw [← Finset.sum_mul,← Finset.mul_sum]]
        ring
  rw [h]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
