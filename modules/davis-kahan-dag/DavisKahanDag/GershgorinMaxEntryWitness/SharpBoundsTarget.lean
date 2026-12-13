import DavisKahanDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace DavisKahanDag.GershgorinMaxEntryWitness


theorem gershgorin_max_entry_ok : DavisKahanDag.Specs.GershgorinMaxEntryWitnessSpec := by
  classical
  intro n A v lam hn he
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => |v k|)
    ⟨j, Finset.mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hj).trans_le (hmax j (Finset.mem_univ _))
  have h := he i
  rw [← Finset.sum_erase_add _ _ hi] at h
  have hr : (lam - A i i) * v i = ∑ k ∈ Finset.univ.erase i, A i k * v k := by
    rw [sub_mul, ← h, add_sub_cancel_right]
  refine ⟨i, (mul_le_mul_iff_right₀ hp).mp ?_⟩
  rw [← abs_mul, mul_comm (v i), hr, mul_comm (|v i|)]
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase i, |A i k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase i, |A i k| * |v i| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

end DavisKahanDag.GershgorinMaxEntryWitness
