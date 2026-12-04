import TwinJacobsthal.FirstMomentAveraging
import Mathlib.Tactic.FieldSimp

namespace TwinJacobsthal
open scoped BigOperators

/-- Density after excluding two distinct classes at every modulus in S. -/
def twoResidueDensity (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 2/(p : ℚ))

def twoResidueAllowed (p b : ℕ) : Finset ℕ := Finset.range p \ {0,b}

theorem twoResidueAllowed_card {p b : ℕ} (hb : 0 < b) (hbp : b < p) :
    (twoResidueAllowed p b).card = p-2 := by
  have hs : ({0,b} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr hbp
  rw [twoResidueAllowed,Finset.card_sdiff hs]
  simp [ne_of_gt hb,Ne.symm (ne_of_gt hb)]

theorem twoResidueDensity_pos {S : Finset ℕ} (h3 : ∀ p ∈ S, 3 ≤ p) :
    0 < twoResidueDensity S := by
  apply Finset.prod_pos
  intro p hp
  have hpq : (2 : ℚ) < p := by exact_mod_cast (show 2 < p by have := h3 p hp; omega)
  have hpos : (0 : ℚ) < p := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hpos).mpr (by simpa using hpq))

/-- CRT gives the exact product density for any two distinct local residues. -/
theorem twoResidue_density_card (S : Finset ℕ) (b : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hb : ∀ p ∈ S, 0 < b p ∧ b p < p) :
    ((crtAllowedResidues S (fun p => twoResidueAllowed p (b p))).card : ℚ) /
      (∏ p ∈ S, (p : ℚ)) = twoResidueDensity S := by
  rw [crtAllowedResidues_card S _ hpos hcop (by
    intro p hp a ha
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1)]
  simp_rw [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [twoResidueAllowed_card (hb p hp).1 (hb p hp).2]
  have hp2 : 2 ≤ p := by have := hb p hp; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos p hp))
  rw [Nat.cast_sub hp2]
  push_cast
  field_simp

/-- The exact finite averaging bound, expressed directly as local prime tests. -/
theorem exists_sparse_twoResidue_sieve (S T : Finset ℕ) (b : ℕ → ℕ) (B : ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hb : ∀ p ∈ S, 0 < b p ∧ b p < p)
    (hbound : (T.card : ℚ)*twoResidueDensity S < (B : ℚ)+1) :
    ∃ a : ℕ, a < ∏ p ∈ S, p ∧
      (T.filter (fun x => ∀ p ∈ S, (a+x)%p ≠ 0 ∧ (a+x)%p ≠ b p)).card ≤ B := by
  let A := crtAllowedResidues S (fun p => twoResidueAllowed p (b p))
  have hm : 0 < ∏ p ∈ S, p := Finset.prod_pos hpos
  have hmQ : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hm
  have hd : (A.card : ℚ)/(∏ p ∈ S, (p : ℚ)) = twoResidueDensity S :=
    twoResidue_density_card S b hpos hcop hb
  have hi : T.card*A.card < (∏ p ∈ S,p)*(B+1) := by
    rw [← hd, ← mul_div_assoc] at hbound
    have hh := (div_lt_iff₀ hmQ).mp hbound
    have hh' : (T.card : ℚ)*A.card < (∏ p ∈ S,(p : ℚ))*(B+1) := by nlinarith
    rw [← Nat.cast_prod] at hh'
    exact_mod_cast hh'
  obtain ⟨a,ha,hcount⟩ := exists_translation_survivors_le hm A T
    (fun _ hh => crtAllowedResidues_bounded hh) hi
  refine ⟨a,ha,?_⟩
  have heq : T.filter (fun x => (a+x)%(∏ p ∈ S,p) ∈ A) =
      T.filter (fun x => ∀ p ∈ S, (a+x)%p ≠ 0 ∧ (a+x)%p ≠ b p) := by
    apply Finset.filter_congr
    intro x hx
    rw [mod_mem_crtAllowedResidues S _ hpos]
    apply forall₂_congr
    intro p hp
    simp [twoResidueAllowed,Nat.mod_lt _ (hpos p hp)]
  rwa [heq] at hcount

end TwinJacobsthal
