import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Minimum Number of Covering Primes Certifying Riesel's Conjectured Smallest k = 509,203 (`Every n >= 1 has 509203 * 2^n - 1 divisible by one of C = 6 primes {3, 5, 7, 13, 17, 241}`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ (S.card : ℝ) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S, p ∣ (509203 * 2 ^ n - 1)

end SharpBounds

namespace SharpBounds
private theorem periodReduce (n t p : ℕ) (h : 2^t ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%t) [MOD p] := by
  calc
    2^n = 2^(n%t) * (2^t)^(n/t) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%t) * 1^(n/t) [MOD p] := (h.pow (n/t)).mul_left _
    _ = _ := by simp
private def primesS : Finset ℕ := {3,5,7,13,17,241}
private def pickS (i : ℕ) : ℕ := (#[3, 5, 3, 241, 3, 5, 3, 13, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 7] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesS : ∀ i : Fin 24, let p := pickS i;
    p ∈ primesS ∧ (2^24 ≡ 1 [MOD p]) ∧ (509203*2^i.val ≡ 1 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringS (n : ℕ) : ∃ p ∈ primesS, p ∣ (509203*2^n-1) := by
  let i : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesS i
  have e := (periodReduce n 24 _ per).mul_left 509203
  refine ⟨pickS i,mem,?_⟩
  exact (e.trans val).symm.dvd'
theorem target_bound : target_pred (6) := by
  refine ⟨primesS,?_,by norm_num [primesS],?_⟩
  · intro p hp
    simp only [primesS,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact fun n _ => coveringS n
end SharpBounds

#print axioms SharpBounds.target_bound
