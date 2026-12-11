import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hensel–Lehman single-valuation root-sieving identity: for distinct prime ℓ ∤ a, #{n ∈ (0, ℓ²) : n ≡ a (mod ℓ) ∧ ¬(ℓ² ∣ n)} = ℓ. -/
def hensel_lehman_cofactor_spec : Prop :=
  ∀ (ℓ a : ℕ), Nat.Prime ℓ → a < ℓ →
    ((Finset.Ico 0 (ℓ ^ 2)).filter (fun n => n % ℓ = a)).card = ℓ

theorem target_lemma : hensel_lehman_cofactor_spec := by
  intro p a hp ha
  have he : (Finset.Ico 0 (p^2)).filter (fun n => n%p=a) = (Finset.range p).image (fun j => a+p*j) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Ico,zero_le,true_and,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hn,he⟩
      refine ⟨n/p,(Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hn),?_⟩
      rw [←he,Nat.mod_add_div]
    · rintro ⟨j,hj,rfl⟩
      refine ⟨?_,by simp [Nat.mod_eq_of_lt ha]⟩
      have ht := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj)
      nlinarith only [ht,ha]
  rw [he,Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hij)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
