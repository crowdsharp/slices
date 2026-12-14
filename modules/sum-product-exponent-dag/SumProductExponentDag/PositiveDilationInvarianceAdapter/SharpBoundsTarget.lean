import SumProductExponentDag.Specs
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SumProductExponentDag.PositiveDilationInvarianceAdapter


private noncomputable def pairImage (op : ℝ → ℝ → ℝ) (A : Finset ℝ) :=
  A.biUnion (fun x => A.image (op x))

private lemma transport (op : ℝ → ℝ → ℝ) (s t : ℝ → ℝ) (A : Finset ℝ)
    (h : ∀ x y, op (s x) (s y) = t (op x y)) :
    pairImage op (A.image s) = (pairImage op A).image t := by
  ext z
  simp only [pairImage,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hz⟩
    exact ⟨op x y,⟨x,hx,y,hy,rfl⟩,(h x y).symm.trans hz⟩
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,hz⟩
    exact ⟨s x,⟨x,hx,rfl⟩,s y,⟨y,hy,rfl⟩,(h x y).trans hz⟩

theorem positive_dilation_sum_prod_ok : SumProductExponentDag.Specs.PositiveDilationInvarianceAdapterSpec := by

  intro A lam hL
  have h₁ : Function.Injective (fun x : ℝ => lam*x) :=
    fun _ _ h => mul_left_cancel₀ hL.ne' h
  have h₂ : Function.Injective (fun x : ℝ => (lam*lam)*x) :=
    fun _ _ h => mul_left_cancel₀ (mul_pos hL hL).ne' h
  refine ⟨Finset.card_image_of_injective _ h₁,?_⟩
  change max (pairImage (·+·) (A.image (fun x => lam*x))).card
      (pairImage (·*·) (A.image (fun x => lam*x))).card =
    max (pairImage (·+·) A).card (pairImage (·*·) A).card
  rw [transport (·+·) (fun x => lam*x) (fun x => lam*x) A (by intros; ring),
    transport (·*·) (fun x => lam*x) (fun x => (lam*lam)*x) A (by intros; ring),
    Finset.card_image_of_injective _ h₁, Finset.card_image_of_injective _ h₂]


end SumProductExponentDag.PositiveDilationInvarianceAdapter
