import PlunneckeRuzsaDag.Specs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

open scoped Classical

namespace PlunneckeRuzsaDag.RuzsaDifferenceTriangleWitness


theorem ruzsa_diff_triangle_ok : PlunneckeRuzsaDag.Specs.RuzsaDifferenceTriangleWitnessSpec := by
  classical
  open scoped Pointwise in
  intro U V W sub
  have hs (A B : Finset ℤ) : sub A B = A - B := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hx
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_sub.mpr ⟨a, ha, b, hb, he⟩
    · intro hx
      obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_sub.mp hx
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, he⟩
  have hneg : (W - V).image (fun x => -x) = V - W := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sub]
    constructor
    · rintro ⟨_, ⟨w, hw, v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, w, hw, (neg_sub w v).symm⟩
    · rintro ⟨v, hv, w, hw, rfl⟩
      exact ⟨w - v, ⟨w, hw, v, hv, rfl⟩, neg_sub w v⟩
  have hc : (V - W).card = (W - V).card := by
    rw [← hneg, Finset.card_image_of_injective _ neg_injective]
  rw [hs, hs, hs, hc, mul_comm V.card]
  exact Finset.ruzsa_triangle_inequality_sub_sub_sub U V W

end PlunneckeRuzsaDag.RuzsaDifferenceTriangleWitness
