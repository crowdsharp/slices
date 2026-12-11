import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimal Sum of Moduli ∑_{m∈M} m ≤ C of a Distinct-Moduli Covering System of ℤ (m ≥ 2) (`exists M subseteq N_{>=2}, a : N -> N, (forall n in [1, lcm(M)], exists m in M, n % m = a(m) % m) and sum_{m in M} m <= C  (sharp 27 via {2,3,4,6,12})`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : Finset ℕ) (a : ℕ → ℕ), M.Nonempty ∧ (∀ m ∈ M, 2 ≤ m) ∧ (∀ n ∈ Finset.Icc 1 (M.lcm id), ∃ m ∈ M, n % m = a m % m) ∧ ((M.sum id : ℕ) : ℝ) ≤ C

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
theorem target_bound : target_pred (27) := by
  refine ⟨mods,a,⟨2,by decide⟩,?_,fun n _ => cov n,?_⟩
  · intro m hm
    simp only [mods,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  · exact_mod_cast (show mods.sum id ≤ 27 by decide)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
