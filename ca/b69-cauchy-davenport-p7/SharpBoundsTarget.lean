import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Cauchy–Davenport theorem over `ZMod 7` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Finset (ZMod 7), A.Nonempty → B.Nonempty →
    C * min (7 : ℝ) ((A.card : ℝ) + (B.card : ℝ) - 1) ≤
      (((A.product B).image (fun p => p.1 + p.2)).card : ℝ)

end SharpBounds

namespace SharpBounds
open scoped Pointwise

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

theorem target_bound : target_pred (1) := by
  intro A B ha hb
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := ZMod.cauchy_davenport (by norm_num : Nat.Prime 7) ha hb
  have hh : ((min 7 (A.card+B.card-1):ℕ):ℝ) ≤ (((A+B).card:ℕ):ℝ) := by exact_mod_cast h
  have hpos : 1 ≤ A.card+B.card := by have := ha.card_pos; omega
  simp only [Nat.cast_min,Nat.cast_sub hpos,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
  rw [one_mul,imagePair]
  exact hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
