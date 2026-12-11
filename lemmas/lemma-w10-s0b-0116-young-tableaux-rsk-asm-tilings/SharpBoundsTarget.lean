import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0116_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0116_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0116-young-tableaux-rsk-asm-tilings`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0116-young-tableaux-rsk-asm-tilings/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0116-young-tableaux-rsk-asm-tilings`) feeding `summit-young-tableaux-rsk-asm-tilings` (Hook-Length Young Tableaux, RSK, Alternating Sign Matrices & Tilings Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 35/4) -/
def w10_s0b_0116_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((35 : ℝ) / (4 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((70 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_0116_spec := by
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
