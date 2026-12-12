import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- 3-element positive set sum-product lower bound: `max(|A+A|, |A·A|) ≥ C` (`C = 5`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = 3 → (∀ a ∈ A, 1 ≤ a) →
    C ≤ max (((A.product A).image (fun p => p.1 + p.2)).card : ℝ)
            (((A.product A).image (fun p => p.1 * p.2)).card : ℝ)

end SharpBounds

namespace SharpBounds

private theorem sixCard (a b c d e f : ℕ) (h₁ : a<b) (h₂ : b<c) (h₃ : c<d) (h₄ : d<e) (h₅ : e<f) :
    ({a,b,c,d,e,f} : Finset ℕ).card = 6 := by
  have ha : a ∉ ({b,c,d,e,f}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have hb : b ∉ ({c,d,e,f}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have hc : c ∉ ({d,e,f}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have hd : d ∉ ({e,f}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have he : e ∉ ({f}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,Finset.card_insert_of_notMem hc,
    Finset.card_insert_of_notMem hd,Finset.card_insert_of_notMem he,Finset.card_singleton]

theorem target_bound : target_pred (6) := by
  intro A hA hp
  let v := A.orderEmbOfFin hA
  let a := v 0
  let b := v 1
  let c := v 2
  have ha : a ∈ A := A.orderEmbOfFin_mem hA 0
  have hb : b ∈ A := A.orderEmbOfFin_mem hA 1
  have hc : c ∈ A := A.orderEmbOfFin_mem hA 2
  have hab : a < b := v.strictMono (by decide : (0:Fin 3)<1)
  have hbc : b < c := v.strictMono (by decide : (1:Fin 3)<2)
  have ha₀ : 0 < a := hp a ha
  have hadd {s t : ℕ} (hs : s∈A) (ht : t∈A) :
      s+t ∈ (A.product A).image (fun p => p.1+p.2) :=
    Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩
  have hmul {s t : ℕ} (hs : s∈A) (ht : t∈A) :
      s*t ∈ (A.product A).image (fun p => p.1*p.2) :=
    Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩
  rcases lt_trichotomy (a+c) (b+b) with hlt|he|hgt
  ·
    let P : Finset ℕ := {a+a,a+b,a+c,b+b,b+c,c+c}
    have hsub : P ⊆ (A.product A).image (fun p => p.1 + p.2) := by
      intro n hn
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hadd ha ha
      · exact hadd ha hb
      · exact hadd ha hc
      · exact hadd hb hb
      · exact hadd hb hc
      · exact hadd hc hc
    have hcP : P.card = 6 := sixCard (a+a) (a+b) (a+c) (b+b) (b+c) (c+c) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [hcP] at hc
    exact le_trans (by exact_mod_cast hc) (le_max_left _ _)
  · have haZ : (a:ℤ) < b := by exact_mod_cast hab
    have heZ : (a:ℤ)+c=b+b := by exact_mod_cast he
    have hs : 0 < ((b:ℤ)-a)^2 := sq_pos_of_ne_zero (by omega)
    have hm := congrArg (fun x : ℤ => (a:ℤ)*x) heZ
    have hcross : a*c < b*b := by
      have h : (a:ℤ)*c < (b:ℤ)*b := by nlinarith only [hm,hs]
      exact_mod_cast h
    let P : Finset ℕ := {a*a,a*b,a*c,b*b,b*c,c*c}
    have hsub : P ⊆ (A.product A).image (fun p => p.1 * p.2) := by
      intro n hn
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hmul ha ha
      · exact hmul ha hb
      · exact hmul ha hc
      · exact hmul hb hb
      · exact hmul hb hc
      · exact hmul hc hc
    have hcP : P.card = 6 := sixCard (a*a) (a*b) (a*c) (b*b) (b*c) (c*c) (Nat.mul_lt_mul_of_pos_left hab ha₀) (Nat.mul_lt_mul_of_pos_left hbc ha₀) hcross (Nat.mul_lt_mul_of_pos_left hbc (by omega)) (Nat.mul_lt_mul_of_pos_right hbc (by omega))
    have hc := Finset.card_le_card hsub
    rw [hcP] at hc
    exact le_trans (by exact_mod_cast hc) (le_max_right _ _)
  ·
    let P : Finset ℕ := {a+a,a+b,b+b,a+c,b+c,c+c}
    have hsub : P ⊆ (A.product A).image (fun p => p.1 + p.2) := by
      intro n hn
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hadd ha ha
      · exact hadd ha hb
      · exact hadd hb hb
      · exact hadd ha hc
      · exact hadd hb hc
      · exact hadd hc hc
    have hcP : P.card = 6 := sixCard (a+a) (a+b) (b+b) (a+c) (b+c) (c+c) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [hcP] at hc
    exact le_trans (by exact_mod_cast hc) (le_max_left _ _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
