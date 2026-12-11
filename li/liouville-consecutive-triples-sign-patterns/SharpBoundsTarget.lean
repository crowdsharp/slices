import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Hildebrand–MRT Realized Consecutive Liouville 3-Tuple Sign Pattern Count (All 8 of {±1}³ Occur) (`liouville-consecutive-triples-sign-patterns`):
    Exact count (8) of distinct length-3 ±1 sign patterns realized by consecutive values of the Liouville function. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 8 ∧
  let liouv (n : ℕ) : Bool := n.primeFactorsList.length % 2 == 0
  C ≤ (((Finset.Icc 1 40).image (fun n => (liouv n, liouv (n + 1), liouv (n + 2)))).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (8) := by
  refine ⟨le_rfl, ?_⟩
  let B : Finset (Bool × Bool × Bool) := {(false, false, false), (false, false, true), (false, true, false), (false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)}
  let f (n : ℕ) := (n.primeFactorsList.length % 2 == 0,
      (n+1).primeFactorsList.length % 2 == 0, (n+2).primeFactorsList.length % 2 == 0)
  change (8 : ℝ) ≤ ((Finset.Icc 1 40).image f).card
  have hc : B.card = 8 := by decide
  have hs : B ⊆ (Finset.Icc 1 40).image f := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨11, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨2, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨3, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨8, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨4, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨9, by decide, by dsimp [f] <;> decide +kernel⟩
    · exact Finset.mem_image.mpr ⟨14, by decide, by dsimp [f] <;> decide +kernel⟩
  have h := Finset.card_le_card hs
  rw [hc] at h
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
