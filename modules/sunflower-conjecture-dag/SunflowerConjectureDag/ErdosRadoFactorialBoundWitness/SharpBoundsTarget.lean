import SunflowerConjectureDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SunflowerConjectureDag.ErdosRadoFactorialBoundWitness

open SunflowerConjectureDag.Specs
open scoped BigOperators

private theorem width_one (r : ℕ) (hr : 3 ≤ r)
    (F : Finset (Finset ℕ)) (hWidth : ∀ A ∈ F, A.card = 1)
    (hf : r - 1 < F.card) : HasRSunflower r F := by
  obtain ⟨S,hSF,hSr⟩ := Finset.exists_subset_card_eq (by omega : r ≤ F.card)
  refine ⟨S,hSF,hSr,∅,?_⟩
  intro A hA B hB hne
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
  have hAeq : ({x} : Finset ℕ) = A :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxA)
      (by simp [hWidth A (hSF hA)])
  have hBeq : ({x} : Finset ℕ) = B :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxB)
      (by simp [hWidth B (hSF hB)])
  exact hne (hAeq.symm.trans hBeq)

private theorem lift_fiber (r : ℕ) (F : Finset (Finset ℕ)) (x : ℕ)
    (h : HasRSunflower r ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x))) :
    HasRSunflower r F := by
  obtain ⟨P,hPG,hPr,K,hCore⟩ := h
  have hAvoid (B : Finset ℕ) (hB : B ∈ P) : x ∉ B := by
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp (hPG hB)
    simp
  have hInject : Set.InjOn (insert x) (↑P : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    have h' := congrArg (fun Q : Finset ℕ => Q.erase x) hEq
    simpa [Finset.erase_insert (hAvoid A hA), Finset.erase_insert (hAvoid B hB)] using h'
  refine ⟨P.image (insert x),?_,?_,insert x K,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp (hPG hB)
    rw [Finset.insert_erase (Finset.mem_filter.mp hC).2]
    exact (Finset.mem_filter.mp hC).1
  · rw [Finset.card_image_of_injOn hInject,hPr]
  · intro A hA B hB hAB
    obtain ⟨A',hA',rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B',hB',rfl⟩ := Finset.mem_image.mp hB
    have hAB' : A' ≠ B' := fun e => hAB (congrArg (insert x) e)
    rw [← hCore A' hA' B' hB' hAB']
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert]
    tauto

theorem erdos_rado_factorial_sunflower_ok : SunflowerConjectureDag.Specs.ErdosRadoFactorialBoundWitnessSpec := by
  intro packing r w hr
  induction w with
  | zero => omega
  | succ w ih =>
    intro hw F hUniform hLarge
    by_cases hw0 : w = 0
    · subst w
      exact width_one r hr F hUniform (by simpa using hLarge)
    by_contra hNoFlower
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨H,hH,hHit⟩ := packing r (w+1) hr hw F hFne hUniform hNoFlower
    let fibers (x : ℕ) := F.filter (fun A => x ∈ A)
    have hCover : F ⊆ H.biUnion fibers := by
      intro A hA
      obtain ⟨x,hx⟩ := hHit A hA
      obtain ⟨hxA,hxH⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_biUnion.mpr ⟨x,hxH,Finset.mem_filter.mpr ⟨hA,hxA⟩⟩
    have hSize (x : ℕ) : (fibers x).card ≤ Nat.factorial w * (r-1)^w := by
      by_contra! hBig
      let G := (fibers x).image (fun A => A.erase x)
      have hGCard : G.card = (fibers x).card := by
        apply Finset.card_image_of_injOn
        intro A hA B hB hEq
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        have h' := congrArg (insert x) hEq
        rwa [Finset.insert_erase hxA,Finset.insert_erase hxB] at h'
      have hGU : ∀ B ∈ G, B.card = w := by
        intro B hB
        obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hAF,hxA⟩ := Finset.mem_filter.mp hA
        rw [Finset.card_erase_of_mem hxA,hUniform A hAF]
        omega
      exact hNoFlower (lift_fiber r F x (ih (by omega) G hGU (by rwa [hGCard])))
    have hBound : F.card ≤ Nat.factorial (w+1) * (r-1)^(w+1) := calc
      _ ≤ (H.biUnion fibers).card := Finset.card_le_card hCover
      _ ≤ ∑ x ∈ H, (fibers x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ H, Nat.factorial w * (r-1)^w :=
        Finset.sum_le_sum (fun x _ => hSize x)
      _ = H.card * (Nat.factorial w * (r-1)^w) := by simp
      _ ≤ ((w+1)*(r-1)) * (Nat.factorial w * (r-1)^w) := Nat.mul_le_mul_right _ hH
      _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring
    exact hBound.not_gt hLarge


end SunflowerConjectureDag.ErdosRadoFactorialBoundWitness
