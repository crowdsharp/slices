import AndrewsCurtisDag.Specs
import Mathlib.GroupTheory.Perm.Sign

namespace AndrewsCurtisDag.SignedPermutedGeneratorsAcEliminator
open Specs Relation

private theorem swapStep {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    ReflTransGen ACMove r (fun k => r (Equiv.swap i j k)) := by
  let r₁ := Function.update r i (r i * r j)
  let r₂ := Function.update r₁ i (r₁ i)⁻¹
  let r₃ := Function.update r₂ j (r₂ j * r₂ i)
  let r₄ := Function.update r₃ j (r₃ j)⁻¹
  let r₅ := Function.update r₄ i (r₄ i * r₄ j)
  let r₆ := Function.update r₅ i (r₅ i)⁻¹
  have path : ReflTransGen ACMove r r₆ :=
    (((((ReflTransGen.single (ACMove.mul r i j hij)).tail (ACMove.inv r₁ i)).tail
      (ACMove.mul r₂ j i hij.symm)).tail (ACMove.inv r₃ j)).tail
      (ACMove.mul r₄ i j hij)).tail (ACMove.inv r₅ i)
  have hEq : r₆ = fun k => r (Equiv.swap i j k) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [r₆,r₅,r₄,r₃,r₂,r₁,hij,hij.symm,mul_assoc]
    by_cases hkj : k = j
    · subst k
      simp [r₆,r₅,r₄,r₃,r₂,r₁,hij,hij.symm,mul_assoc]
    simp [r₆,r₅,r₄,r₃,r₂,r₁,hki,hkj,Equiv.swap_apply_of_ne_of_ne]
  exact hEq ▸ path

theorem signed_perm_basis_ac_ok : SignedPermutedGeneratorsAcEliminatorSpec := by
  intro n σ sign hn hσ
  let f (i : Fin n) := FreeGroup.of (σ i)
  let signed (S : Finset (Fin n)) (i : Fin n) :=
    if i ∈ S then (f i)⁻¹ else f i
  have normalize (S : Finset (Fin n)) : ReflTransGen ACMove (signed S) f := by
    induction S using Finset.induction_on with
    | empty =>
      have he : signed ∅ = f := by funext i; simp [signed]
      rw [he]
    | @insert i S hi ih =>
      have he : Function.update (signed (insert i S)) i ((signed (insert i S) i)⁻¹) = signed S := by
        funext j
        by_cases h : j = i
        · subst j
          simp [signed,hi]
        · simp [signed,h]
      exact ((ReflTransGen.single (ACMove.inv (signed (insert i S)) i)).trans
        (he.symm ▸ ih))
  let S := Finset.univ.filter (fun i : Fin n => sign i = false)
  have hs : (fun i => if sign i then FreeGroup.of (σ i) else (FreeGroup.of (σ i))⁻¹) = signed S := by
    funext i
    cases h : sign i <;> simp [S,signed,f,h]
  rw [hs]
  refine (normalize S).trans ?_
  let τ := Equiv.ofBijective σ hσ
  change ReflTransGen ACMove (fun i => FreeGroup.of (τ i)) (fun i => FreeGroup.of i)
  refine Equiv.Perm.swap_induction_on' τ ReflTransGen.refl ?_
  intro π i j hij hπ
  have hm := swapStep (fun k => FreeGroup.of ((π * Equiv.swap i j) k)) i j hij
  change ReflTransGen ACMove (fun k => FreeGroup.of ((π * Equiv.swap i j) k))
    (fun k => FreeGroup.of (((π * Equiv.swap i j) * Equiv.swap i j) k)) at hm
  rw [show (π * Equiv.swap i j) * Equiv.swap i j = π by simp [mul_assoc]] at hm
  exact hm.trans hπ

#print axioms signed_perm_basis_ac_ok
end AndrewsCurtisDag.SignedPermutedGeneratorsAcEliminator
