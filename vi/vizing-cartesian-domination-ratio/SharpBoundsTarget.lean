import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Vizing Cartesian-Product Domination Ratio (γ(G □ H) ≥ C · γ(G) · γ(H)) (`vizing-cartesian-domination-ratio`):
    Universal multiplicative constant C in γ(G □ H) ≥ C · γ(G) · γ(H). -/
def VizingCartesianDominationRatioBound (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (adjG : Fin m → Fin m → Bool) (adjH : Fin n → Fin n → Bool)
    (kG kH : ℕ) (D : Finset (Fin m × Fin n)),
    (∀ u : Fin m, adjG u u = false) → (∀ u₁ u₂ : Fin m, adjG u₁ u₂ = adjG u₂ u₁) →
    (∀ v : Fin n, adjH v v = false) → (∀ v₁ v₂ : Fin n, adjH v₁ v₂ = adjH v₂ v₁) →
    (∀ DG : Finset (Fin m),
      (∀ u : Fin m, u ∈ DG ∨ ∃ u' ∈ DG, adjG u u' = true) → kG ≤ DG.card) →
    (∀ DH : Finset (Fin n),
      (∀ v : Fin n, v ∈ DH ∨ ∃ v' ∈ DH, adjH v v' = true) → kH ≤ DH.card) →
    (∀ (u : Fin m) (v : Fin n),
      (u, v) ∈ D ∨
      (∃ u' : Fin m, (u', v) ∈ D ∧ adjG u u' = true) ∨
      (∃ v' : Fin n, (u, v') ∈ D ∧ adjH v v' = true)) →
    C * (kG : ℝ) * (kH : ℝ) ≤ (D.card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : VizingCartesianDominationRatioBound (1/2) := by
  classical
  intro m n G H g h D _ _ _ _ lbG lbH dom
  let dominates (A : Finset (Fin m)) := ∀ u,u∈A ∨ ∃ a∈A,G u a=true
  let choices := (Finset.univ : Finset (Fin m)).powerset.filter dominates
  have hmem (A : Finset (Fin m)) : A∈choices ↔ dominates A := by simp [choices]
  have hne : choices.Nonempty := ⟨Finset.univ,(hmem _).mpr (fun _ => Or.inl (Finset.mem_univ _))⟩
  obtain ⟨A,hA,hmin⟩ := choices.exists_min_image Finset.card hne
  have hdom := (hmem _).mp hA
  have cover (u : Fin m) : ∃ a∈A,u=a ∨ G u a=true := by
    rcases hdom u with hu|⟨a,ha,hu⟩
    · exact ⟨u,hu,Or.inl rfl⟩
    · exact ⟨a,ha,Or.inr hu⟩
  choose key keyA related using cover
  let cell (a : Fin m) := D.filter (fun q => key q.1=a)
  let proj (a : Fin m) := (cell a).image Prod.snd
  let missing (a : Fin m) (y : Fin n) := ¬(y ∈ proj a ∨ ∃ z∈proj a,H y z=true)
  let row (a : Fin m) := Finset.univ.filter (missing a)
  let col (y : Fin n) := A.filter (fun a => missing a y)
  let layer (y : Fin n) := D.filter (fun q => q.2=y)
  have lift (u : Fin m) (v : Fin n) (huv : (u,v)∈D) : v∈proj (key u) :=
    Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨huv,rfl⟩,rfl⟩
  have perA (a : Fin m) : h ≤ (cell a).card + (row a).card := by
    apply (lbH (proj a ∪ row a) ?_).trans
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    · intro y
      by_cases hbad : missing a y
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩))
      · have hh : y ∈ proj a ∨ ∃ z∈proj a,H y z=true := not_not.mp hbad
        rcases hh with hy|⟨z,hz,ha⟩
        · exact Or.inl (Finset.mem_union_left _ hy)
        · exact Or.inr ⟨z,Finset.mem_union_left _ hz,ha⟩
  have perY (y : Fin n) : (col y).card ≤ (layer y).card := by
    let S := (A \ col y) ∪ (layer y).image Prod.fst
    have hd : dominates S := by
      intro u
      by_cases hh : missing (key u) y
      · rcases dom u y with hd|⟨x,hx,hgx⟩|⟨z,hz,hhz⟩
        · exact False.elim (hh (Or.inl (lift u y hd)))
        · exact Or.inr ⟨x,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩),hgx⟩
        · exact False.elim (hh (Or.inr ⟨z,lift u z hz,hhz⟩))
      · have hk : key u ∈ S := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨keyA u,fun e => hh (Finset.mem_filter.mp e).2⟩)
        rcases related u with hu|hu
        · exact Or.inl (hu ▸ hk)
        · exact Or.inr ⟨key u,hk,hu⟩
    have bound := (hmin S ((hmem _).mpr hd)).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have hs : col y ⊆ A := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hs] at bound
    have := Finset.card_le_card hs
    omega
  have swap : (∑ a∈A,(row a).card) = ∑ y,(col y).card := by
    simp only [row,col,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  have ccount : (∑ a∈A,(cell a).card) = D.card := (Finset.card_eq_sum_card_fiberwise (s:=D) (t:=A) (f:=fun q => key q.1) (fun q _ => keyA q.1)).symm
  have lcount : (∑ y,(layer y).card) = D.card := (Finset.card_eq_sum_card_fiberwise (s:=D) (t:=Finset.univ) (f:=Prod.snd) (fun _ _ => Finset.mem_univ _)).symm
  have h1 := Finset.sum_le_sum (s:=A) (fun a _ => perA a)
  rw [Finset.sum_add_distrib,ccount,swap] at h1
  have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => perY y)
  rw [lcount] at h2
  have h3 : g*h ≤ A.card*h := Nat.mul_le_mul_right _ (lbG A hdom)
  simp only [Finset.sum_const,nsmul_eq_mul] at h1
  change A.card*h ≤ D.card + ∑ y,(col y).card at h1
  have hh : g*h ≤ 2*D.card := (h3.trans h1).trans ((Nat.add_le_add_left h2 D.card).trans_eq (two_mul D.card).symm)
  have hr : (g:ℝ)*h ≤ 2*D.card := by exact_mod_cast hh
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
