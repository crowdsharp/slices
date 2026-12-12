import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Fundamental integer difference-set lower bound: `|A - A| ≥ C * |A| - 1` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty →
    C * (A.card : ℝ) - 1 ≤ (((A.product A).image (fun p => p.1 - p.2)).card : ℝ)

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

private theorem sumsetLower (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + (B.card-1) ≤ (Finset.image₂ (· + ·) A B).card := by
  let a := A.max' ha
  let b := B.min' hb
  have ham : a ∈ A := A.max'_mem ha
  have hbm : b ∈ B := B.min'_mem hb
  let L := A.image (fun x => x+b)
  let R := (B.erase b).image (fun y => a+y)
  have hL : L.card = A.card := Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)
  have hR : R.card = B.card-1 := by
    rw [show R.card = (B.erase b).card from Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)]
    exact Finset.card_erase_of_mem hbm
  have hdis : Disjoint L R := Finset.disjoint_left.mpr (by
    intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hz'
    have hxa := A.le_max' x hx
    have hyy := Finset.mem_erase.mp hy
    have hby : b < y := lt_of_le_of_ne (B.min'_le y hyy.2) (Ne.symm hyy.1)
    omega)
  rw [← hL,← hR,← Finset.card_union_of_disjoint hdis]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_union.mp hz with hl | hr
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image₂.mpr ⟨x,hx,b,hbm,rfl⟩
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image₂.mpr ⟨a,ham,y,(Finset.mem_erase.mp hy).2,rfl⟩

private theorem castSumsetLower (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    (A.card:ℝ)+(B.card:ℝ)-1 ≤ ((Finset.image₂ (· + ·) A B).card:ℝ) := by
  have h : ((A.card+(B.card-1):ℕ):ℝ) ≤ ((Finset.image₂ (· + ·) A B).card:ℝ) :=
    by exact_mod_cast sumsetLower A B ha hb
  push_cast [Nat.cast_sub (show 1 ≤ B.card from hb.card_pos)] at h
  linarith only [h]

theorem target_bound : target_pred (2) := by
  intro A ha
  let B := A.image Neg.neg
  have hB : B.card = A.card := Finset.card_image_of_injective _ neg_injective
  have hBne : B.Nonempty := ha.image _
  have he : Finset.image₂ (· - ·) A A = Finset.image₂ (· + ·) A B := by
    ext z
    simp only [Finset.mem_image₂,B,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,-b,⟨b,hb,rfl⟩,by omega⟩
    · rintro ⟨a,ha,y,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨a,ha,b,hb,by omega⟩
  rw [imagePair,he]
  have h := castSumsetLower A B ha hBne
  rw [hB] at h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
