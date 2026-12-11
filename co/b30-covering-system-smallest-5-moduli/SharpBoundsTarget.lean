import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Smallest size `k ≤ C` of a distinct-moduli covering system of `ℤ` with all moduli `≥ 2` (`C = 5` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ),
    1 ≤ k ∧ (k : ℝ) ≤ C ∧ Function.Injective m ∧ (∀ i, 2 ≤ m i) ∧
    ∀ n : ℤ, ∃ i : Fin k, n ≡ a i [ZMOD (m i : ℤ)]

end SharpBounds

namespace SharpBounds
private def m : Fin 5 → ℕ := ![2,3,4,6,12]
private def a : Fin 5 → ℤ := ![0,0,1,1,11]
theorem target_bound : target_pred (5) := by
  refine ⟨5,a,m,by decide,le_rfl,by decide,by decide,?_⟩
  intro n
  have dis : n%2=0 ∨ n%3=0 ∨ n%4=1 ∨ n%6=1 ∨ n%12=11 := by
    have hi : n%12<12 := Int.emod_lt_of_pos n (by decide)
    have lo : 0≤n%12 := Int.emod_nonneg _ (by decide)
    have e2 := Int.emod_emod_of_dvd n (by decide : (2 : ℤ) ∣ 12)
    have e3 := Int.emod_emod_of_dvd n (by decide : (3 : ℤ) ∣ 12)
    have e4 := Int.emod_emod_of_dvd n (by decide : (4 : ℤ) ∣ 12)
    have e6 := Int.emod_emod_of_dvd n (by decide : (6 : ℤ) ∣ 12)
    have e12 := Int.emod_emod_of_dvd n (by decide : (12 : ℤ) ∣ 12)
    generalize hz : n%12 = r at *
    interval_cases r <;> omega
  rcases dis with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
