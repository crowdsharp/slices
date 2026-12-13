import ErdosTuranBasesDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace ErdosTuranBasesDag.SuperRootDensityUnboundedRepEliminator

open Specs

theorem super_root_bases_elim_ok : SuperRootDensityUnboundedRepEliminatorSpec := by
  intro A hd B
  by_contra! hall
  obtain ⟨N, hN⟩ := hd B
  let S := (Finset.range (N + 1)).filter (fun a => A a = true)
  have hmaps (ab : ℕ × ℕ) (hb : ab ∈ S ×ˢ S) :
      ab.1 + ab.2 ∈ Finset.range (2 * N + 1) := by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
    exact Finset.mem_range.mpr (by omega)
  have hcount := Finset.card_le_mul_card_image_of_maps_to hmaps B (fun n _ =>
    (Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ab.1)
      (fun ab h => by
        dsimp
        have ⟨hp, hs⟩ := Finset.mem_filter.mp h
        have ⟨ha, hb⟩ := Finset.mem_product.mp hp
        have hab : ab.1 + ab.2 = n := hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (Finset.mem_filter.mp ha).2,
          by simpa only [show n - ab.1 = ab.2 by omega] using
            (Finset.mem_filter.mp hb).2⟩)
      (fun ab hab cd hcd hfst => by
        change ab.1 = cd.1 at hfst
        have he : ab.1 + ab.2 = n := (Finset.mem_filter.mp hab).2
        have hf : cd.1 + cd.2 = n := (Finset.mem_filter.mp hcd).2
        exact Prod.ext hfst (by omega))).trans (hall n))
  rw [Finset.card_product, Finset.card_range, ← pow_two] at hcount
  exact (not_lt_of_ge hcount) hN

#print axioms super_root_bases_elim_ok

end ErdosTuranBasesDag.SuperRootDensityUnboundedRepEliminator
