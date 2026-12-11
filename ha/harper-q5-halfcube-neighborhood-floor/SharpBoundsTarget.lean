import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Harper Half-Cube 1-Neighborhood Expansion on Q₅ (|A| ≥ 16 ⇒ |N⁺(A)| ≥ C = 26) (`harper-q5-halfcube-neighborhood-floor`):
    Exact Harper 1-step vertex expansion C = 26 for half-cube subsets |A| >= 16 of Q_5. -/
def HarperQ5HalfcubeNeighborhoodFloorBound (C : ℝ) : Prop :=
  ∀ A : Finset (Fin 5 → Bool),
    16 ≤ A.card →
    let Nplus := Finset.univ.filter (fun y : Fin 5 → Bool =>
      y ∈ A ∨ ∃ x ∈ A, (Finset.univ.filter (fun i : Fin 5 => x i ≠ y i)).card = 1)
    C ≤ (Nplus.card : ℝ)

end SharpBounds

namespace SharpBounds
private abbrev Cube (d : ℕ) := Fin d → Bool
private def hd {d : ℕ} (x y : Cube d) :=
  (Finset.univ.filter fun i => x i ≠ y i).card
private def slice {d : ℕ} (A : Finset (Cube (d+1))) (t : Bool) : Finset (Cube d) :=
  Finset.univ.filter fun x => Fin.cons t x ∈ A

private theorem sumCube {d : ℕ} (f : Cube (d+1) → ℕ) :
    (∑ x, f x) = (∑ x : Cube d, f (Fin.cons false x)) + ∑ x : Cube d, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]
  exact Nat.add_comm _ _

private theorem sliceCard {d : ℕ} (A : Finset (Cube (d+1))) :
    A.card = (slice A false).card + (slice A true).card := by
  have h := sumCube (fun x => if x ∈ A then 1 else 0)
  simpa [slice,Finset.sum_boole] using h

private theorem hdCons {d : ℕ} (s t : Bool) (x y : Cube d) :
    hd (Fin.cons s x) (Fin.cons t y) = (if s=t then 0 else 1) + hd x y := by
  have h := Fin.sum_univ_succ (fun i : Fin (d+1) =>
    if Fin.cons (α := fun _ => Bool) s x i ≠ Fin.cons (α := fun _ => Bool) t y i then (1:ℕ) else 0)
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_boole, Nat.cast_id] at h
  simpa only [hd,ite_not] using h
private def nbr {d : ℕ} (A : Finset (Cube d)) : Finset (Cube d) :=
  Finset.univ.filter fun y => y ∈ A ∨ ∃ x ∈ A, hd x y = 1

private theorem sliceNbr {d : ℕ} (A : Finset (Cube (d+1))) (t : Bool) :
    nbr (slice A t) ⊆ slice (nbr A) t := by
  intro y hy
  rcases (Finset.mem_filter.mp hy).2 with h | ⟨x,hx,hxy⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp h).2⟩⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨Fin.cons t x,(Finset.mem_filter.mp hx).2,?_⟩⟩⟩
    simpa [hdCons] using hxy

private theorem crossNbr {d : ℕ} (A : Finset (Cube (d+1))) (t : Bool) :
    slice A (!t) ⊆ slice (nbr A) t := by
  intro y hy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨Fin.cons (!t) y,(Finset.mem_filter.mp hy).2,?_⟩⟩⟩
  rw [hdCons]
  cases t <;> simp [hd]

private theorem advanceBound {d : ℕ} (f g : ℕ → ℕ)
    (prev : ∀ A : Finset (Cube d), f A.card ≤ (nbr A).card)
    (rule : ∀ a b : Fin (2^d+1), g (a.val+b.val) ≤ max (f a.val) b.val + max (f b.val) a.val)
    (A : Finset (Cube (d+1))) : g A.card ≤ (nbr A).card := by
  have sz (t : Bool) : (slice A t).card < 2^d+1 := by
    have h := Finset.card_le_univ (slice A t)
    simpa [Cube,Nat.lt_succ_iff] using h
  rw [sliceCard A,sliceCard (nbr A)]
  apply (rule ⟨_,sz false⟩ ⟨_,sz true⟩).trans
  apply Nat.add_le_add
  · exact max_le ((prev _).trans (Finset.card_le_card (sliceNbr A false))) (Finset.card_le_card (crossNbr A false))
  · exact max_le ((prev _).trans (Finset.card_le_card (sliceNbr A true))) (Finset.card_le_card (crossNbr A true))

private def profile0 (n : ℕ) : ℕ := ([0, 1] : List ℕ)[n]?.getD 0
private theorem bound0 (A : Finset (Cube 0)) : profile0 A.card ≤ (nbr A).card := by
  have h : A ⊆ nbr A := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hx⟩
  exact (show profile0 A.card ≤ A.card from by cases A.card with
    | zero => decide
    | succ n => cases n <;> simp [profile0]).trans (Finset.card_le_card h)

private def profile1 (n : ℕ) : ℕ := ([0, 2, 2] : List ℕ)[n]?.getD 0
private theorem bound1 : ∀ A : Finset (Cube 1), profile1 A.card ≤ (nbr A).card :=
  advanceBound (d := 0) profile0 profile1 bound0 (by decide)

private def profile2 (n : ℕ) : ℕ := ([0, 3, 4, 4, 4] : List ℕ)[n]?.getD 0
private theorem bound2 : ∀ A : Finset (Cube 2), profile2 A.card ≤ (nbr A).card :=
  advanceBound (d := 1) profile1 profile2 bound1 (by decide)

private def profile3 (n : ℕ) : ℕ := ([0, 4, 6, 7, 7, 8, 8, 8, 8] : List ℕ)[n]?.getD 0
private theorem bound3 : ∀ A : Finset (Cube 3), profile3 A.card ≤ (nbr A).card :=
  advanceBound (d := 2) profile2 profile3 bound2 (by decide)

private def profile4 (n : ℕ) : ℕ := ([0, 5, 8, 10, 11, 11, 13, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16] : List ℕ)[n]?.getD 0
private theorem bound4 : ∀ A : Finset (Cube 4), profile4 A.card ≤ (nbr A).card :=
  advanceBound (d := 3) profile3 profile4 bound3 (by decide)

private def profile5 (n : ℕ) : ℕ := ([0, 6, 10, 13, 15, 16, 16, 19, 21, 22, 22, 24, 25, 25, 26, 26, 26, 28, 29, 29, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32] : List ℕ)[n]?.getD 0
private theorem bound5 : ∀ A : Finset (Cube 5), profile5 A.card ≤ (nbr A).card :=
  advanceBound (d := 4) profile4 profile5 bound4 (by decide)
theorem target_bound : HarperQ5HalfcubeNeighborhoodFloorBound (26) := by
  intro A ha
  have h := bound5 A
  have sz : A.card < 33 := by
    have hc := Finset.card_le_univ A
    simpa [Nat.lt_succ_iff] using hc
  have lookup : ∀ k : Fin 33, 16 ≤ k.val → 26 ≤ profile5 k.val := by decide
  exact_mod_cast (lookup ⟨_,sz⟩ ha).trans h
end SharpBounds

#print axioms SharpBounds.target_bound
