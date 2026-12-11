import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.LYM

namespace SharpBounds

/-- LYM inequality for any antichain in `Finset (Fin 3)`: `∑ A ∈ 𝒜, 1 / C(3, |A|) ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ 𝒜 : Finset (Finset (Fin 3)),
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B → A = B) →
    ∑ A ∈ 𝒜, (1 : ℝ) / ((Nat.choose 3 A.card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro A h
  have ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 3))) :=
    fun x hx y hy hne hxy => hne (h x hx y hy hxy)
  simpa only [one_div,Fintype.card_fin] using
    (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) ha)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
