import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_ruzsa_difference_triangle_injection_spec : Prop :=
  ∀ (U V W : Finset ℤ),
    let sub := fun X Y : Finset ℤ => (X.product Y).image (fun p => p.1 - p.2)
    V.card * (sub U W).card ≤ (sub U V).card * (sub V W).card
open scoped Pointwise
theorem target_lemma : lemma_ruzsa_difference_triangle_injection_spec := by
  intro U V W
  change V.card * (U-W).card ≤ (U-V).card * (V-W).card
  have h : -(W-V) = V-W := by
    ext x
    rw [Finset.mem_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, v, hv, rfl⟩ := Finset.mem_sub.1 hy
      exact Finset.mem_sub.2 ⟨v, hv, w, hw, by omega⟩
    · intro hx
      obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_sub.1 hx
      exact ⟨w-v, Finset.mem_sub.2 ⟨w, hw, v, hv, rfl⟩, by omega⟩
  rw [← h, Finset.card_neg, Nat.mul_comm V.card]
  exact Finset.ruzsa_triangle_inequality_sub_sub_sub U V W
#print axioms target_lemma
end CrowdSharp.Lemmas
