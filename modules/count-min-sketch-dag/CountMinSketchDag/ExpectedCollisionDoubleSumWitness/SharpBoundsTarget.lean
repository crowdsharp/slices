import CountMinSketchDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace CountMinSketchDag.ExpectedCollisionDoubleSumWitness


theorem expected_collision_sum_ok : CountMinSketchDag.Specs.ExpectedCollisionDoubleSumWitnessSpec := by
  classical
  intro U S B H f i _ _ hf hcoll
  let C (s : Fin S) := Finset.univ.filter (fun j : Fin U => H s j = H s i)
  let g (s : Fin S) := ∑ j ∈ (C s).erase i, f j
  let F := ∑ j : Fin U, f j
  have hg (s : Fin S) : (∑ j ∈ C s, f j) - f i = g s := by
    have hm : i ∈ C s := by simp [C]
    rw [← Finset.sum_erase_add _ _ hm, add_sub_cancel_right]
  have hb (j : Fin U) : (B : ℝ) * ((Finset.univ.filter
      (fun s : Fin S => j ≠ i ∧ H s j = H s i)).card : ℝ) ≤ (S : ℝ) := by
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using (show (B : ℝ) * ((Finset.univ.filter
          (fun s : Fin S => H s j = H s i)).card : ℝ) ≤ (S : ℝ) by exact_mod_cast hcoll j hj)
  have hform (s : Fin S) : g s =
      ∑ j : Fin U, if j ≠ i ∧ H s j = H s i then f j else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp [C]
  have hswap : (∑ s, g s) = ∑ j : Fin U,
      ((Finset.univ.filter (fun s : Fin S => j ≠ i ∧ H s j = H s i)).card : ℝ) * f j := by
    simp_rw [hform]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (B : ℝ) * (∑ s : Fin S, ((∑ j ∈ C s, f j) - f i)) ≤ (S : ℝ) * F
  simp_rw [hg]
  rw [hswap, Finset.mul_sum, show F = ∑ j : Fin U, f j from rfl, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb j) (hf j)

end CountMinSketchDag.ExpectedCollisionDoubleSumWitness
