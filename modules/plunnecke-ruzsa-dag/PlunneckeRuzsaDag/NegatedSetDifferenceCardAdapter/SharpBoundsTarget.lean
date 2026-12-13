import PlunneckeRuzsaDag.Specs

open scoped Classical

namespace PlunneckeRuzsaDag.NegatedSetDifferenceCardAdapter


theorem neg_set_diff_card_ok : PlunneckeRuzsaDag.Specs.NegatedSetDifferenceCardAdapterSpec := by
  classical
  intro A B negA
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨⟨b, y⟩, hby, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb, hy⟩ := Finset.mem_product.mp hby
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by simp [add_comm]⟩
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine Finset.mem_image.mpr ⟨(b, -a), Finset.mem_product.mpr ⟨hb, ?_⟩, by simp [add_comm]⟩
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

end PlunneckeRuzsaDag.NegatedSetDifferenceCardAdapter
