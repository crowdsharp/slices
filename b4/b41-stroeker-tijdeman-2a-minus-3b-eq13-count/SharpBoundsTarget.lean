import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Double-Collision Solution Count #{(a, b) ∈ [1, 20]² : 2^a − 3^b = 13} ≥ C (Pillai–Stroeker–Tijdeman) (`|{(a, b) in [1..20]^2 : 2^a - 3^b = 13}| >= C  (1 -> sharp 2: (4, 1) and (8, 5))`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 20 ×ˢ Finset.Icc 1 20).filter (fun ab => (2 : ℤ) ^ ab.1 - (3 : ℤ) ^ ab.2 = 13)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  let S : Finset (ℕ × ℕ) := {(4,1),(8,5)}
  have hc : S.card=2 := by decide
  unfold target_pred
  apply Nat.cast_le.mpr
  calc
   2 = S.card := hc.symm
   _ ≤ _ := Finset.card_le_card (by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc])
end SharpBounds

#print axioms SharpBounds.target_bound
