import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0651_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0651_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0651-brooks-vizing-grotzsch`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0651-brooks-vizing-grotzsch/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0651-brooks-vizing-grotzsch`) feeding `summit-brooks-vizing-grotzsch` (Brooks, Vizing, Petersen Class-2 & Grötzsch Triangle-Free Coloring):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 37/17) -/
def w12_s0d_0651_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((37 : ℝ) / (17 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((74 : ℝ) / (17 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0651_spec := by
  intro n x
  have hterm (i j : Fin n) : (x i - x j)^2 = (x i)^2 - (2*x i)*x j + (x j)^2 := by ring
  have hdiag : (∑ i : Fin n, ∑ _j : Fin n, (x i)^2) =
      (n:ℝ) * ∑ i : Fin n, (x i)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hdiag' : (∑ _i : Fin n, ∑ j : Fin n, (x j)^2) =
      (n:ℝ) * ∑ j : Fin n, (x j)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross : (∑ i : Fin n, ∑ j : Fin n, (2*x i)*x j) =
      2*(∑ i : Fin n, x i)^2 := by
    calc
      _ = ∑ i : Fin n, (2*x i)*(∑ j : Fin n, x j) := by simp only [Finset.mul_sum]
      _ = (∑ i : Fin n, 2*x i)*(∑ j : Fin n, x j) := (Finset.sum_mul ..).symm
      _ = (2*(∑ i : Fin n, x i))*(∑ j : Fin n, x j) :=
        congrArg (fun z : ℝ => z*(∑ j : Fin n, x j)) (Finset.mul_sum ..).symm
      _ = _ := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hdiag, hdiag', hcross]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
