import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Solution Count #{(a, b) ∈ [1, 20]² : |2^a − 3^b| = 1} ≥ C (Levi ben Gershon 1343) (`|{(a, b) in [1..20]^2 : |2^a - 3^b| = 1}| >= C  (2 -> sharp 3: (1,1), (2,1), (3,2))`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 20 ×ˢ Finset.Icc 1 20).filter (fun ab => ((2 : ℤ) ^ ab.1 - (3 : ℤ) ^ ab.2).natAbs = 1)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  let S : Finset (ℕ × ℕ) := {(1,1),(2,1),(3,2)}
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
