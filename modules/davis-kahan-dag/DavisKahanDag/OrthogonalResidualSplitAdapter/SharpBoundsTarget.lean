import DavisKahanDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace DavisKahanDag.OrthogonalResidualSplitAdapter

theorem orthogonal_residual_split_ok : Specs.OrthogonalResidualSplitAdapterSpec := by
  intro n A E u v a b hu hv hAu hAv
  let c := ∑ i, v i * u i
  let w (i : Fin n) := v i - c * u i
  refine ⟨w, ?_, ?_, ?_⟩
  · calc
      (∑ i, w i * u i) = ∑ i, (v i * u i - c * (u i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w]
        ring
      _ = c - c * 1 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
      _ = 0 := by ring
  · change (∑ i, (w i)^2) = 1 - c^2
    calc
      (∑ i, (w i)^2) = ∑ i, ((v i)^2 + c^2 * (u i)^2 - (2*c) * (v i*u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w]
        ring
      _ = 1 + c^2 * 1 - (2*c)*c := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, hv]
      _ = _ := by ring
  · intro i
    have h1 : (∑ j, A i j * w j) = (∑ j, A i j * v j) - c * (∑ j, A i j * u j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [w]
      ring
    have h2 := hAv i
    simp_rw [add_mul, Finset.sum_add_distrib] at h2
    rw [h1, hAu i]
    dsimp [w]
    linear_combination h2

#print axioms orthogonal_residual_split_ok

end DavisKahanDag.OrthogonalResidualSplitAdapter
