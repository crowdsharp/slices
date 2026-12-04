import TwinJacobsthal.ResidueCounts
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

namespace TwinJacobsthal
open scoped BigOperators

/-- Reduction of a canonical product residue to each local modulus. -/
def crtResidueMap (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (x : Fin (∏ p ∈ S, p)) (p : S) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hpos p.val p.property)⟩

theorem crtResidueMap_surjective (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime) :
    Function.Surjective (crtResidueMap S hpos) := by
  classical
  intro f
  let a : ℕ → ℕ := fun p => if h : p ∈ S then (f ⟨p, h⟩).val else 0
  have hn : ∀ p ∈ S, p ≠ 0 := fun p hp => ne_of_gt (hpos p hp)
  let x := Nat.chineseRemainderOfFinset a (fun p => p) S hn hcop
  have hx : x.val < ∏ p ∈ S, p := Nat.chineseRemainderOfFinset_lt_prod a (fun p => p) hn hcop
  refine ⟨⟨x.val, hx⟩, ?_⟩
  funext p
  apply Fin.ext
  have h := x.property p.val p.property
  change x.val % p.val = (f p).val
  simpa [a, Nat.ModEq, p.property, Nat.mod_eq_of_lt (f p).isLt] using h

/-- CRT is a bijection, not merely an existence statement. -/
theorem crtResidueMap_bijective (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime) :
    Function.Bijective (crtResidueMap S hpos) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨crtResidueMap_surjective S hpos hcop, ?_⟩
  simp only [Fintype.card_fin, Fintype.card_pi]
  exact (Finset.prod_coe_sort S (fun p => p)).symm

/-- Canonical product residues satisfying all local allowed-residue restrictions. -/
def crtAllowedResidues (S : Finset ℕ) (A : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ S, p)).filter fun x => ∀ p ∈ S, x % p ∈ A p

theorem crtAllowedResidues_bounded {S : Finset ℕ} {A : ℕ → Finset ℕ} {a : ℕ}
    (ha : a ∈ crtAllowedResidues S A) : a < ∏ p ∈ S, p :=
  Finset.mem_range.mp (Finset.mem_filter.mp ha).1

/-- Independent local choices multiply exactly under CRT. -/
theorem crtAllowedResidues_card (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ p ∈ S, ∀ a ∈ A p, a < p) :
    (crtAllowedResidues S A).card = ∏ p ∈ S, (A p).card := by
  classical
  let f : crtAllowedResidues S A → (p : S) → A p.val := fun x p =>
    ⟨x.val % p.val, (Finset.mem_filter.mp x.property).2 p.val p.property⟩
  have hb := crtResidueMap_bijective S hpos hcop
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hmap : crtResidueMap S hpos ⟨x.val, crtAllowedResidues_bounded x.property⟩ =
        crtResidueMap S hpos ⟨y.val, crtAllowedResidues_bounded y.property⟩ := by
      funext p
      apply Fin.ext
      exact congrArg Subtype.val (congrFun he p)
    exact congrArg Fin.val (hb.1 hmap)
  have hs : Function.Surjective f := by
    intro g
    let g' : (p : S) → Fin p.val := fun p =>
      ⟨(g p).val, hcanonical p.val p.property (g p).val (g p).property⟩
    obtain ⟨x, hx⟩ := hb.2 g'
    have hxA : x.val ∈ crtAllowedResidues S A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr x.isLt, ?_⟩
      intro p hp
      have he := congrArg Fin.val (congrFun hx ⟨p, hp⟩)
      change x.val % p = (g ⟨p, hp⟩).val at he
      rw [he]
      exact (g ⟨p, hp⟩).property
    refine ⟨⟨x.val, hxA⟩, ?_⟩
    funext p
    apply Subtype.ext
    exact congrArg Fin.val (congrFun hx p)
  have hc := Fintype.card_of_bijective ⟨hi, hs⟩
  have hc' : (crtAllowedResidues S A).card = ∏ p : S, (A p.val).card := by
    simpa only [Fintype.card_coe, Fintype.card_pi] using hc
  exact hc'.trans (Finset.prod_coe_sort S (fun p => (A p).card))

/-- Product-modulus membership is equivalent to every local residue condition. -/
theorem mod_mem_crtAllowedResidues (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (x : ℕ) :
    x % (∏ p ∈ S, p) ∈ crtAllowedResidues S A ↔ ∀ p ∈ S, x % p ∈ A p := by
  have hprod : 0 < ∏ p ∈ S, p := Finset.prod_pos hpos
  simp only [crtAllowedResidues, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt x hprod, true_and]
  apply forall₂_congr
  intro p hp
  rw [Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem (fun q => q) hp)]

theorem crtAllowedResidues_nonempty (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ p ∈ S, ∀ a ∈ A p, a < p)
    (hne : ∀ p ∈ S, (A p).Nonempty) : (crtAllowedResidues S A).Nonempty := by
  apply Finset.card_pos.mp
  rw [crtAllowedResidues_card S A hpos hcop hcanonical]
  exact Finset.prod_pos (fun p hp => Finset.card_pos.mpr (hne p hp))

/-- CRT and strict residue counting give the intersection discrepancy for arbitrary local sets. -/
theorem crt_intersection_discrepancy (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ p ∈ S, ∀ a ∈ A p, a < p)
    (hne : ∀ p ∈ S, (A p).Nonempty) (L : ℕ) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S, t % p ∈ A p).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, ((A p).card : ℚ) / p| < ∏ p ∈ S, ((A p).card : ℚ) := by
  have heq : (Finset.range L).filter (fun t => ∀ p ∈ S, t % p ∈ A p) =
      (Finset.range L).filter (fun t => t % (∏ p ∈ S, p) ∈ crtAllowedResidues S A) := by
    apply Finset.filter_congr
    intro t _
    exact (mod_mem_crtAllowedResidues S A hpos t).symm
  have h := residue_set_count_discrepancy L (crtAllowedResidues S A)
    (crtAllowedResidues_nonempty S A hpos hcop hcanonical hne)
    (fun _ ha => crtAllowedResidues_bounded ha)
  rw [crtAllowedResidues_card S A hpos hcop hcanonical, Nat.cast_prod] at h
  rw [heq, Finset.prod_div_distrib]
  simpa only [Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc] using h

end TwinJacobsthal
