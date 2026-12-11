import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0754_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0754_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0754-young-tableaux-rsk-asm-tilings`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0754-young-tableaux-rsk-asm-tilings/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0754-young-tableaux-rsk-asm-tilings`) feeding `summit-young-tableaux-rsk-asm-tilings` (Hook-Length Young Tableaux, RSK, Alternating Sign Matrices & Tilings Summit):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 17/20) -/
def w12_s0d_0754_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((17 : ℝ) / (20 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((34 : ℝ) / (20 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0754_spec := by
  intro n x
  have hexpand : ∀ i, (∑ j : Fin n, (x i - x j)^2) =
      (n:ℝ)*(x i)^2 - (2*x i)*(∑ j : Fin n, x j) + ∑ j : Fin n, (x j)^2 := by
    intro i
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
