import GrahamPollakDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
namespace GrahamPollakDag.UnderdeterminedKernelWitness
open GrahamPollakDag.Specs
theorem underdetermined_kernel_ok : UnderdeterminedKernelWitnessSpec := by
  intro k n M hkn
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x q => ∑ u : Fin n, M q u * x u
      map_add' := by
        intro x y
        funext q
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext q
        change (∑ u : Fin n, M q u * (a * x u)) = a * ∑ u : Fin n, M q u * x u
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring }
  have hninj : ¬ Function.Injective F := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp at h
    omega
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hninj
  refine ⟨x - y, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    exact hne (funext (fun u => sub_eq_zero.mp
      (Classical.byContradiction (fun hne => h ⟨u, hne⟩))))
  · intro q
    have hz : F (x - y) = 0 := by rw [map_sub, heq, sub_self]
    exact congrFun hz q
#print axioms underdetermined_kernel_ok
end GrahamPollakDag.UnderdeterminedKernelWitness
