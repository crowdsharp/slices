import MirskyErdosSzekeresDag.Specs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

open scoped Classical

namespace MirskyErdosSzekeresDag.ProductFinPigeonholeCollisionAdapter


theorem prod_fin_pigeonhole_ok : MirskyErdosSzekeresDag.Specs.ProductFinPigeonholeCollisionAdapterSpec := by
  intro r s a b
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k => (a k, b k)) (by simp)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, h1, h2⟩
  · exact ⟨j, i, h, h1.symm, h2.symm⟩

end MirskyErdosSzekeresDag.ProductFinPigeonholeCollisionAdapter
