import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_gauss_quadrature_square_node_impossibility/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gauss Quadrature Degree-2n Impossibility Lemma (No n-Node Rule Integrates ∏_{i=1}^n (x − x_i)² Exactly) (`lemma-gauss-quadrature-square-node-impossibility`): Proves that 2n − 1 is the absolute theoretical ceiling for n-node quadrature: the degree-2n nonnegative polynomial ∏_{i=1}^n (t − x_i)² vanishes at every node (giving quadrature sum 0) yet has strictly positive integral over [−1, 1]. -/
def lemma_gauss_quadrature_square_node_impossibility_spec : Prop :=
  ∀ (n : ℕ) (x w : Fin n → ℝ),
    let F : Polynomial ℝ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) ^ 2
    (∑ i : Fin n, w i * F.eval (x i) = 0) ∧
    0 < ∫ t in (-1 : ℝ)..1, F.eval t

theorem target_lemma : lemma_gauss_quadrature_square_node_impossibility_spec := by
  classical
  intro n x w F
  have heval (t : ℝ) : F.eval t = ∏ i : Fin n, (t - x i) ^ 2 := by
    simp only [F, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · apply Finset.sum_eq_zero
    intro i hi
    rw [heval, Finset.prod_eq_zero hi, mul_zero]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
  · have hab : (-1 : ℝ) < 1 := by norm_num
    obtain ⟨c, hc, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finset (Finset.univ.image x)
    refine intervalIntegral.integral_pos hab F.continuous.continuousOn ?_ ?_
    · intro t _
      rw [heval]
      exact Finset.prod_nonneg fun i _ => sq_nonneg _
    · refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
      rw [heval]
      apply Finset.prod_pos
      intro i _
      have hne : c ≠ x i := fun he => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
