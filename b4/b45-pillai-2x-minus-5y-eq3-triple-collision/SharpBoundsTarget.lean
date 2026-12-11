import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Triple Pillai Collision Count #{(x, y) ∈ [1, 15] × [0, 10] : 2^x − 5^y = 3} ≥ C (Exact 3 Solutions) (`|{(x,y) in [1,15] x [0,10] : 2^x - 5^y = 3}| >= C  (2 -> sharp 3: (2,0), (3,1), (7,3))`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 15 ×ˢ Finset.Icc 0 10).filter (fun xy => 5 ^ xy.2 + 3 = 2 ^ xy.1)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  let S : Finset (ℕ × ℕ) := {(2,0),(3,1),(7,3)}
  have hc : S.card=3 := by decide
  unfold target_pred
  apply Nat.cast_le.mpr
  calc
   3 = S.card := hc.symm
   _ ≤ _ := Finset.card_le_card (by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc])
end SharpBounds

#print axioms SharpBounds.target_bound
