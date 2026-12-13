import FarkasAlternativeDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace FarkasAlternativeDag.ProjectedResidualSeparatingDualWitness

-- Residual orthogonality is adapted from CrowdSharp record #1714.
private theorem dualPair {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i, (∑ j, A i j*x j)*y i) = ∑ j, x j*(∑ i, A i j*y i) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl
private theorem residualEq {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (h : ∑ j, x j*(∑ i, A i j*(b i-∑ k, A i k*x k)) = 0) :
    (∑ i, b i*(b i-∑ k, A i k*x k)) = ∑ i, (b i-∑ k, A i k*x k)^2 := by
  let r i := b i-∑ k, A i k*x k
  have h0 : ∑ i, (∑ k, A i k*x k)*r i=0 := (dualPair A x r).trans h
  have hi i : b i*r i = r i^2 + (∑ k, A i k*x k)*r i := by dsimp [r]; ring
  change ∑ i, b i*r i = ∑ i, r i^2
  simp only [hi,Finset.sum_add_distrib,h0,add_zero]
theorem projected_residual_sep_ok : FarkasAlternativeDag.Specs.ProjectedResidualSeparatingDualWitnessSpec := by
  intro m n A b x _ hne hdual hortho
  let r (i : Fin m) := b i - ∑ j, A i j * x j
  refine ⟨fun i => -r i, fun j => ?_, ?_⟩
  · simpa only [mul_neg, Finset.sum_neg_distrib] using (neg_nonneg.mpr (hdual j))
  · obtain ⟨i, hi⟩ := hne
    have hn : r i ≠ 0 := sub_ne_zero.mpr hi
    have hp : 0 < ∑ j, (r j)^2 := (sq_pos_of_ne_zero hn).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i))
    have h := residualEq A b x hortho
    change (∑ j, b j * r j) = ∑ j, (r j)^2 at h
    simp only [mul_neg, Finset.sum_neg_distrib, h, neg_neg_iff_pos] at *
    exact hp

end FarkasAlternativeDag.ProjectedResidualSeparatingDualWitness
