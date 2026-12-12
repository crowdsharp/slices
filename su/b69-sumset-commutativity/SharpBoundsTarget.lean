import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.NAry

namespace SharpBounds

/-- Sumset cardinality symmetry `| |A + B| - |B + A| | ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Finset ℤ,
    |(((A.product B).image (fun p => p.1 + p.2)).card : ℝ) -
     (((B.product A).image (fun p => p.1 + p.2)).card : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds

private theorem imagePair {α β γ : Type*} [DecidableEq γ] (f : α → β → γ)
    (A : Finset α) (B : Finset β) :
    (A.product B).image (fun p => f p.1 p.2) = Finset.image₂ f A B := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,hz⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image₂.mpr ⟨a,ha,b,hb,hz⟩
  · intro h
    obtain ⟨a,ha,b,hb,hz⟩ := Finset.mem_image₂.mp h
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,hz⟩

theorem target_bound : target_pred (0) := by
  intro A B
  have he : Finset.image₂ (·+·) A B = Finset.image₂ (·+·) B A := by
    ext z
    simp only [Finset.mem_image₂]
    constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,add_comm b a⟩
  rw [imagePair,imagePair,he,sub_self,abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
