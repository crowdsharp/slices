import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Erdős Minimal Distinct-Moduli Covering System Reciprocal Sum ∑_{m∈M} 1/m ≤ C (Exact 4/3 on {2, 3, 4, 6, 12}) (`min{sum_{m in M} 1/m : M subset [2, 12] distinct covering Z} <= C  (3/2 -> sharp 4/3)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ M : Finset ℕ, M ⊆ Finset.Icc 2 12 ∧ (∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ m ∈ M, n % m = a m % m) ∧ (M.sum (fun m => (1 : ℝ) / (m : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
private def mods : Finset ℕ := ({2,3,4,6,12} : Finset ℕ)
private def a (m : ℕ) : ℕ := if m=2 ∨ m=3 then 0 else if m=12 then 11 else 1
private theorem cov (n : ℕ) : ∃ m ∈ mods, n%m = a m %m := by
  have dis : n%2=0 ∨ n%3=0 ∨ n%4=1 ∨ n%6=1 ∨ n%12=11 := by
    have hi : n%12<12 := Nat.mod_lt n (by decide)
    have e2 := Nat.mod_mod_of_dvd n (by decide : (2 : ℕ) ∣ 12)
    have e3 := Nat.mod_mod_of_dvd n (by decide : (3 : ℕ) ∣ 12)
    have e4 := Nat.mod_mod_of_dvd n (by decide : (4 : ℕ) ∣ 12)
    have e6 := Nat.mod_mod_of_dvd n (by decide : (6 : ℕ) ∣ 12)
    have e12 := Nat.mod_mod_of_dvd n (by decide : (12 : ℕ) ∣ 12)
    generalize hz : n%12 = r at *
    interval_cases r <;> omega
  rcases dis with h | h | h | h | h
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨4,by decide,h⟩
  · exact ⟨6,by decide,h⟩
  · exact ⟨12,by decide,h⟩
theorem target_bound : target_pred (4/3) := by
  refine ⟨mods,by decide,⟨a,cov⟩,?_⟩
  norm_num [mods,Finset.sum_insert]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
