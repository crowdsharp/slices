import LoomisWhitneyDag.Specs
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace LoomisWhitneyDag.DimTwoPlanarLoomisWhitneyEliminator


theorem dim_two_loomis_whitney_ok : LoomisWhitneyDag.Specs.DimTwoPlanarLoomisWhitneyEliminatorSpec := by
  classical
  intro n S
  let mask (i : Fin 2) (x : Fin 2 → Fin n) (j : Fin 2) :=
    if j = i then (none : Option (Fin n)) else some (x j)
  let both (x : Fin 2 → Fin n) := (mask 0 x, mask 1 x)
  have hinj : Function.Injective both := by
    intro x y h
    funext j
    fin_cases j
    · have hz := congrFun (congrArg Prod.snd h) (0 : Fin 2)
      simpa [both, mask] using hz
    · have hz := congrFun (congrArg Prod.fst h) (1 : Fin 2)
      simpa [both, mask] using hz
  have hsub : S.image both ⊆ (S.image (mask 0)).product (S.image (mask 1)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  change S.card ^ 1 ≤ ∏ i : Fin 2, (S.image (mask i)).card
  rw [pow_one]
  rw [Fin.prod_univ_two, ← Finset.card_product, ← Finset.card_image_of_injective S hinj]
  exact Finset.card_le_card hsub

end LoomisWhitneyDag.DimTwoPlanarLoomisWhitneyEliminator
