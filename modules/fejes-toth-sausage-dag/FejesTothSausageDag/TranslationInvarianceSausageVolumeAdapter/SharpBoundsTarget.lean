import FejesTothSausageDag.Specs
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FejesTothSausageDag.TranslationInvarianceSausageVolumeAdapter

open Specs MeasureTheory

theorem translation_inv_sausage_vol_ok : TranslationInvarianceSausageVolumeAdapterSpec := by
  intro k c shift tube
  have hs : tube (fun i a => c i a + shift a) = (fun x => x + (-shift)) ⁻¹' tube c := by
    ext x
    change (∃ w : Fin (k + 2) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ _ ≤ 1) ↔
      (∃ w : Fin (k + 2) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ _ ≤ 1)
    refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
    have hsums (a : Fin 5) : (∑ i, w i * (c i a + shift a)) = (∑ i, w i * c i a) + shift a := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
    simp only [Pi.add_apply, Pi.neg_apply, hsums]
    have heq : (∑ a : Fin 5, (x a - ((∑ i, w i * c i a) + shift a)) ^ 2) =
        ∑ a : Fin 5, (x a + -shift a - ∑ i, w i * c i a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [heq]
  rw [hs, measure_preimage_add_right]

#print axioms translation_inv_sausage_vol_ok

end FejesTothSausageDag.TranslationInvarianceSausageVolumeAdapter
