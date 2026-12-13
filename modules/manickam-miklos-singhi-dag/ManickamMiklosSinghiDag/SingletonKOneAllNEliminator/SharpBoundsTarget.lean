import ManickamMiklosSinghiDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ManickamMiklosSinghiDag.SingletonKOneAllNEliminator

open ManickamMiklosSinghiDag.Specs

theorem singleton_k1_mms_ok : SingletonKOneAllNEliminatorSpec := by
  classical
  intro n x hn hx
  have hnon : ∃ i, 0 ≤ x i := by
    by_contra! h
    let i₀ : Fin n := ⟨0, hn⟩
    have hneg : (∑ i : Fin n, x i) < ∑ _i : Fin n, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => (h i).le) ⟨i₀, Finset.mem_univ _, h i₀⟩
    simpa [not_lt.mpr hx] using hneg
  obtain ⟨i, hi⟩ := hnon
  unfold HasMmsThreshold
  simp only [Nat.sub_self, Nat.choose_zero_right]
  exact Finset.card_pos.mpr ⟨{i}, by simpa [Finset.mem_filter, Finset.mem_powersetCard] using hi⟩

#print axioms singleton_k1_mms_ok

end ManickamMiklosSinghiDag.SingletonKOneAllNEliminator
